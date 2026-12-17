#!/usr/bin/env python3
"""Check that every access, retag and deallocation of the tracked byte that the aliasing
instrumentation emits goes through a checked wrapper.

usage: check_event_sites.py <kani repository root>

The stub proof's model has one step per event at the tracked byte, and the Verus proofs cover the
library functions that apply an event to the monitor. What they cannot see is the path from the
compiler's emission points to those functions. This script checks it on the source:

  1. The instrumentation lowers every `Action` in one place (`fn insert` of
     `check_aliasing.rs`). For each arm, the models it calls (directly, through the methods it
     calls, and through the actions it lowers again with `self.insert`) are resolved as the
     watched-tag monitor runs them (`WATCHED_MODELS`, which footprint contracts force:
     `watched_monitor`) to the library functions with that marker.
  2. In the library, the functions that apply an event to the monitor's state at the tracked
     byte are found by their calls: `watched_access_hint` (access), `watched_dealloc_hint`
     (deallocation), `watched_new_borrow_hint` (retag), `watched_fp_keep_new` (a keep: a retag
     without access), `watched_end_protector` (a protector end, an access). Calls on the proof's
     simulation (`&mut f.sim`) are not events of the harness's state.
  3. Every library function that applies such an event is a reviewed wrapper (`WRAPPERS`), and
     calls its hooks before the event (and, for some, after it): those of the harness after the
     proof's call (`fp_after_call_event`, `fp_after_call_borrow`, `fp_after_call_end`), the footprint checks (wildcard
     accesses in a proof and after a stub, deallocations in a proof of memory that existed at the
     call, entry retags through a kept unknown tag) and assume mode (`fp_assume_result`).
  4. The actions of each kind (`EVENT_ACTIONS`) reach a wrapper of that kind: no event is
     dropped. Every other action reaches no wrapper: no event is applied by an action that is not
     reviewed as one.
  5. The table-monitor models that event actions call are all replaced in `WATCHED_MODELS`: none
     runs the tag-table monitor while the watched-tag monitor is the one that is checked.
  6. No model call outside the lowering of actions (a method that `insert` does not reach)
     reaches a wrapper: the instrumentation emits events only as actions.
  7. The monitor's event functions have no marker: the instrumentation cannot call them, only
     the wrappers.
  8. A stub's checks (from its start to its gate) and its keeps (from mark 7 to mark 13) run
     alone: outside specification mode, `watched_fp_stub_begin` and `watched_fp_args_begin` fail
     closed inside another stub's checks, and `watched_fp_stub_begin` and `watched_fp_keeps_begin`
     inside its keeps; the gate and mark 13 end them, and no other function writes the two flags.
     The marks are lowered to those functions, and the stub's start (`Action::FpStubStart`) at
     the entry of every footprint stub. So the events between a stub's marks are its own, as the
     model's stub program has them.
  9. A stub returns only after its gate and its keeps, and a footprint proof's check closure only
     after its end check: the compiler gives each such body ghost flags, false at its entry, set
     by the gate, by mark 13 and by the end check (mark 2), and checks them at every return,
     failing as unsupported where one is not set; every stub's tail has marks 7 and 13. So a stub
     runs its whole program, and a proof's obligation is checked on every path of its body.

What a script cannot check is listed in `LIMITS` (printed with `--limits`).
Exit status 0 when every check holds."""
import os
import re
import sys

LIMITS = """What this check does not cover:
  - Completeness: that the instrumentation emits an action for every access, retag and
    deallocation that a MIR body performs under Tree Borrows (the logic of statement_actions,
    terminator_actions and the retag rules). That is MIR semantics; the test suites and the Miri
    comparisons cover it.
  - Arguments and position: that each action passes the right place, tag, size, write flag,
    UnsafeCell mask, protection, guard, and is inserted before or after the right statement.
  - Memory events outside the instrumented MIR: CBMC's own havocs (contract assigns clauses,
    loop contracts, which the loop model handles), code that is not instrumented (Kani's library,
    the model's module: is_instrumented), and foreign functions (reported unsupported elsewhere).
  - Macro expansion and dispatch: the script reads source text. It takes a call `m::f(` inside
    `wrun!` to be the selected monitor's `f`, and a call by name to be the function of that name.
  - The stub's marks: that the macros emit mark 3 before the stub's items, its gate after them,
    mark 7 before its keeps and mark 13 after them, and that the user code a stub runs between
    them (field holders, clauses) runs in specification mode; that the macros reject control flow
    that leaves a clause (their tests cover it; check 9 is the second line).
  - The wrappers' logic: it checks that the hooks are called, and in which order, not what they
    decide. The decisions are proved in Verus where the logic was moved into the verified files
    (the `fp_after_call_*` and keep functions of `aliasing_footprint_monitor.rs`); the early returns of the
    wrappers (specifications, a byte the event does not cover) are by reading."""

# The monitor's functions that change permissions at the tracked byte, by kind.
EVENT_FNS = {
    'watched_access_hint': 'access',
    'watched_dealloc_hint': 'dealloc',
    'watched_new_borrow_hint': 'retag',
    'watched_fp_keep_new': 'keep',
    'watched_end_protector': 'end',
}

# The reviewed wrappers: kinds, hooks before the first event call, hooks after it.
WRAPPERS = {
    'watched_aliasing_access_bytes': ({'access'}, ['fp_after_call_event()', 'fp_wild_undecided('],
                                      ['fp_assume_result(']),
    'watched_aliasing_dealloc': ({'dealloc'}, ['fp_after_call_event()', 'fp_wild_undecided(',
                                               'fp_free_undecided()'], []),
    # In the proof's top-level call, a protected entry retag into the tracked object through a
    # tag the havoc kept unknown fails as undecided (`fp_unknown_entry_retag`).
    'watched_aliasing_new_borrow_bytes': ({'retag'}, ['fp_after_call_borrow(', 'fp_unknown_entry_retag('],
                                          []),
    'watched_aliasing_end_protector': ({'end'}, ['fp_after_call_end('], ['fp_assume_result(']),
    'watched_fp_event': ({'access', 'dealloc'}, ['fp_after_call_event()', 'watched_fp_wild('], []),
    # A keep has no access and no `fp_after_call_*` hook (`check_after_call_sites.py`, its rule 3); a keep whose
    # logic is still in the glue calls `watched_new_borrow_hint` itself.
    'fp_keep_new': ({'keep'}, [], []),
}

# Wrappers whose new borrow is a keep.
KEEP_WRAPPERS = {'fp_keep_new'}

# The tag-table monitor's functions that apply events.
TABLE_EVENTS = ['monitor_access', 'monitor_dealloc', 'monitor_new_borrow', 'monitor_end_protector',
                'monitor_wildcard_access']

# The actions that are events, and the kinds each must reach.
EVENT_ACTIONS = {
    'Access': {'access'},
    'AccessCount': {'access'},
    'AccessStrlen': {'access'},
    'AccessBytes': {'access'},
    'ReadOutsideCells': {'access'},
    'UnmodeledRetag': {'access'},
    'Dealloc': {'dealloc'},
    'NewBorrow': {'retag'},
    'DropRetag': {'retag'},
    'EndProtector': {'end'},
    # The end of the protector of a place passed in place, at the call's return, through the
    # same wrapper as the entry retags' protector ends (`WatchedEndProtector`).
    'EndInPlaceProtector': {'end'},
    'FpItem': {'access', 'dealloc'},
    'FpKeep': {'keep'},
}

# A stub's guards (check 8): each function's snippets, in order (whitespace ignored).
GUARDS = [
    ('watched_fp_stub_begin', ['if wfp_calls!(spec) != 0 { return; }',
                               'if f.stub_checks | f.stub_keeps { super::unsupported(',
                               'f.stub_checks = true;']),
    ('watched_fp_args_begin', ['if wfp_calls!(spec) != 0 { return; }',
                               'if f.stub_checks { super::unsupported(']),
    ('watched_fp_gate_ok', ['if wfp_calls!(spec) == 0 { f.stub_checks = false; }']),
    ('watched_fp_keeps_begin', ['if wfp_calls!(spec) != 0 { return; }',
                                'if f.stub_checks | f.stub_keeps { super::unsupported(',
                                'f.stub_keeps = true;']),
    ('watched_fp_keeps_done', ['if wfp_calls!(spec) != 0 { return; }',
                               'wfp!().stub_keeps = false;']),
]
# The guards' models, and the mark (or action) whose lowering calls each.
GUARD_MODELS = {
    'WatchedFpStubBegin': 'watched_fp_stub_begin',
    'WatchedFpArgsBegin': 'watched_fp_args_begin',
    'WatchedFpGateOk': 'watched_fp_gate_ok',
    'WatchedFpKeepsBegin': 'watched_fp_keeps_begin',
    'WatchedFpKeepsDone': 'watched_fp_keeps_done',
}
GUARD_ARMS = {
    'WatchedFpStubBegin': 'FpStubStart',
    'WatchedFpArgsBegin': 'FpArgsBegin',
    'WatchedFpKeepsBegin': '7',
    'WatchedFpKeepsDone': '13',
}

# The start of every footprint stub, at its entry (check 8), in `check_aliasing.rs` (whitespace
# ignored): of every body of a footprint stub that holds the start's mark, which only the unreachable
# body of a contract closure that the unit does not use lacks; mark 3 lowers to nothing.
START_SNIPPETS = [
    'let stub_start = fp.stub.is_some() && holds_stub_start(&body);',
    'if stub_start { let mut instrumenter = Instrumenter::new(tcx, &body, instance, self); '
    'instrumenter.fp = fp.clone(); let mut source = if body.blocks()[0].statements.is_empty() { '
    'SourceInstruction::Terminator { bb: 0 } } else { SourceInstruction::Statement { idx: 0, bb: 0 '
    '} }; instrumenter.insert( &mut body, Action::FpStubStart, &mut source, '
    'InsertPosition::Before, ); }',
]
# A stub's and a proof's returns (check 9), in `check_aliasing.rs` (whitespace ignored): the
# ghost flags, false at the body's entry, set at the gate, at mark 13 and at the end check (mark 2),
# and checked at every return, where a flag that is not set fails as unsupported.
RETURN_SNIPPETS = [
    'if phases.contains(&3) { self.fp_gate_ran = Some(body.new_local(Ty::bool_ty(), span, '
    'Mutability::Mut)); self.fp_keeps_ran = Some(body.new_local(Ty::bool_ty(), span, '
    'Mutability::Mut)); }',
    'if phases.contains(&0) { self.fp_end_ran = Some(body.new_local(Ty::bool_ty(), span, '
    'Mutability::Mut)); }',
    'for local in [self.fp_gate_ran, self.fp_keeps_ran, self.fp_end_ran].into_iter().flatten() '
    '{ let action = Action::FpSetFlag { local, value: false }; self.insert(body, action, &mut '
    'source, InsertPosition::Before); }',
    'Action::FpSetFlag { local, value } => { body.assign_to( Place::from(local), Rvalue::Use('
    'bool_operand(value, span),',
    'Action::FpReturnCheck { flags, msg } => { let mut ok = flags[0]; for flag in &flags[1..] { ok '
    '= body.insert_binary_op( BinOp::BitAnd, Operand::Copy(Place::from(ok)), '
    'Operand::Copy(Place::from(*flag)), source, position, ); } body.insert_check('
    '&self.pass.unknown_check_type, source, position, Some(ok), msg); }',
]
RETURN_ARM = [
    'if let (Some(gate), Some(keeps)) = (self.fp_gate_ran, self.fp_keeps_ran) { before.push('
    'Action::FpReturnCheck { flags: vec![gate, keeps], msg: MSG_FP_STUB_EARLY_RETURN, }); }',
    'if let Some(end) = self.fp_end_ran { before.push(Action::FpReturnCheck { flags: vec![end], '
    'msg: MSG_FP_PROOF_EARLY_RETURN, }); }',
]
# Each flag and the arm of the marks' lowering that sets it (`_`: the gate, mark 5 or excluded).
FLAG_ARMS = {'fp_gate_ran': '_', 'fp_keeps_ran': '13', 'fp_end_ran': '2'}
# Every stub's tail has mark 7 and mark 13, keeps or not.
MACRO_SNIPPETS = [
    ('footprint.rs', 'stub_tail', [
        'pub const MARK_TAIL: u8 = 7;',
        'pub const MARK_KEEPS_END: u8 = 13;',
        'let keeps_begin = mark(MARK_TAIL);',
        'let keeps_end = mark(MARK_KEEPS_END);',
        'quote!({ #keeps_begin #keeps #same_rets #keeps_end #release })',
    ]),
]

GLUE = ['aliasing.rs', 'aliasing_watched.rs', 'aliasing_footprint.rs']
MONITOR = ['aliasing_footprint_monitor.rs', 'aliasing_watched_monitor.rs',
           'aliasing_watched_monitor_k.rs', 'aliasing_watched_monitor_m.rs']


def strip_comments(text):
    """The text without `//` comments (string literals kept)."""
    out, i = [], 0
    while i < len(text):
        if text.startswith('//', i):
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
            continue
        if text[i] == '"':
            j = i + 1
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            out.append(text[i:j + 1])
            i = j + 1
            continue
        out.append(text[i])
        i += 1
    return ''.join(out)


def block_end(text, i):
    """The index of the brace that closes the one at `i` (comments already stripped)."""
    depth, j = 0, i
    while j < len(text):
        c = text[j]
        if c == '"':
            j += 1
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
        elif c == '{':
            depth += 1
        elif c == '}':
            depth -= 1
            if depth == 0:
                return j
        j += 1
    return len(text) - 1


def functions(text):
    """(name, start, body) of every `fn` with a body in `text` (comments stripped)."""
    out = []
    for m in re.finditer(r'\bfn\s+([A-Za-z_][A-Za-z0-9_]*)', text):
        i = text.find('{', m.end())
        semi = text.find(';', m.end())
        if i < 0 or (0 <= semi < i):
            continue
        out.append((m.group(1), m.start(), text[i:block_end(text, i) + 1]))
    return out


def main(root, errors):
    comp = os.path.join(root, 'kani-compiler/src/kani_middle')
    lib = os.path.join(root, 'library/kani_core/src')
    ca = strip_comments(open(os.path.join(comp, 'transform/check_aliasing.rs')).read())
    kf = strip_comments(open(os.path.join(comp, 'kani_functions.rs')).read())
    macros = {'footprint.rs': strip_comments(open(os.path.join(
        root, 'library/kani_macros/src/sysroot/contracts/footprint.rs')).read())}
    tmod = strip_comments(open(os.path.join(comp, 'transform/mod.rs')).read())

    # Models and their markers.
    marker = {v: s for s, v in re.findall(r'#\[strum\(serialize\s*=\s*"(\w+)"\)\]\s*(\w+)\s*,', kf)}

    # Library functions: by marker (the whole library), and the glue's bodies by name.
    fn_of_marker, glue, mon_marked = {}, {}, []
    files = []
    for top, _, names in os.walk(os.path.join(root, 'library')):
        files += [os.path.join(top, n) for n in names if n.endswith('.rs')]
    for path in sorted(files):
        f = os.path.basename(path)
        in_core = os.path.dirname(path) == lib
        text = strip_comments(open(path).read())
        for m in re.finditer(r'#\[kanitool::fn_marker\s*=\s*"(\w+)"\]', text):
            n = re.search(r'\bfn\s+([A-Za-z_][A-Za-z0-9_]*)', text[m.end():])
            if n:
                fn_of_marker.setdefault(m.group(1), set()).add(n.group(1))
                if in_core and f in MONITOR:
                    mon_marked.append((f, n.group(1)))
        if in_core and f in GLUE:
            for name, _, body in functions(text):
                glue.setdefault(name, []).append(body)

    # 7. The monitor's event functions have no marker.
    for f, name in mon_marked:
        if name in EVENT_FNS:
            errors.append(f'{f}: the monitor function {name} has a marker: the instrumentation '
                          'could call it without a wrapper')

    # 8. A stub's checks (mark 3 to its gate) and its keeps (mark 7 to mark 13) run alone.
    norm = lambda t: re.sub(r'\s+', '', t)
    for name, snippets in GUARDS:
        bodies = glue.get(name, [])
        if len(bodies) != 1:
            errors.append(f'glue: {len(bodies)} definitions of {name}, not one')
            continue
        b, at = norm(bodies[0]), 0
        for snip in snippets:
            i = b.find(norm(snip), at)
            if i < 0:
                errors.append(f'glue: {name} does not have, in order: {snip}')
                break
            at = i + len(norm(snip))
    allowed = {('stub_checks', 'watched_fp_stub_begin'), ('stub_checks', 'watched_fp_gate_ok'),
               ('stub_keeps', 'watched_fp_keeps_begin'), ('stub_keeps', 'watched_fp_keeps_done')}
    for name, bodies in glue.items():
        for b in bodies:
            for flag in re.findall(r'\b(stub_checks|stub_keeps)\s*=(?!=)', b):
                if (flag, name) not in allowed:
                    errors.append(f'glue: {name} writes {flag}')
    for model, fn in GUARD_MODELS.items():
        if fn_of_marker.get(marker.get(model, ''), set()) != {fn}:
            errors.append(f'kani_functions.rs: KaniModel::{model} is not {fn}')
    for model, arm in GUARD_ARMS.items():
        uses = [m.start() for m in re.finditer(r'KaniModel::' + model + r'\b', ca)]
        if len(uses) != 1:
            errors.append(f'check_aliasing.rs: KaniModel::{model} is called {len(uses)} times, '
                          'not once')
            continue
        heads = list(re.finditer(r'(?:\b(\d+)|Action::(\w+)(?:\s*\{[^}]*\})?)\s*=>\s*\{',
                                 ca[:uses[0]]))
        got = (heads[-1].group(1) or heads[-1].group(2)) if heads else None
        if got != arm:
            errors.append(f'check_aliasing.rs: KaniModel::{model} is in the arm {got}, not {arm}')

    nca = norm(ca)
    for snip in START_SNIPPETS:
        if nca.count(norm(snip)) != 1:
            errors.append(f'check_aliasing.rs: not once: {snip}')
    mark3 = re.search(r'\b3\s*=>\s*\{', ca)
    if not mark3 or norm(ca[mark3.end() - 1:block_end(ca, mark3.end() - 1) + 1]) != '{}':
        errors.append('check_aliasing.rs: mark 3 lowers to something: the stub starts at its entry')

    # 9. A stub returns only after its gate and its keeps, a proof's check closure only after its
    #    end check.
    for snip in RETURN_SNIPPETS:
        if nca.count(norm(snip)) != 1:
            errors.append(f'check_aliasing.rs: not once: {snip}')
    ret = re.search(r'TerminatorKind::Return\s*=>\s*\{', ca)
    if not ret:
        errors.append('check_aliasing.rs: no arm for TerminatorKind::Return')
    else:
        arm = norm(ca[ret.end() - 1:block_end(ca, ret.end() - 1) + 1])
        for snip in RETURN_ARM:
            if norm(snip) not in arm:
                errors.append(f'check_aliasing.rs: the Return arm does not have: {snip}')
    set_true = r'Action::FpSetFlag\s*\{\s*local,\s*value:\s*true\s*\}'
    sets = [m.start() for m in re.finditer(set_true, ca)]
    if len(sets) != len(FLAG_ARMS):
        errors.append(f'check_aliasing.rs: {len(sets)} flags set true, not {len(FLAG_ARMS)}')
    for flag, arm_want in FLAG_ARMS.items():
        setter = (r'if let Some\(local\) = self\.' + flag + r'\s*\{\s*self\.insert\(\s*body,\s*'
                  + set_true)
        hits = [m.start() for m in re.finditer(setter, ca)]
        if len(hits) != 1:
            errors.append(f'check_aliasing.rs: {flag} is set {len(hits)} times, not once')
            continue
        heads = list(re.finditer(r'(?:\b(\d+)|(_))\s*=>\s*\{', ca[:hits[0]]))
        got = (heads[-1].group(1) or heads[-1].group(2)) if heads else None
        if got != arm_want:
            errors.append(f'check_aliasing.rs: {flag} is set in the arm {got}, not {arm_want}')
    for f, name, snippets in MACRO_SNIPPETS:
        text = norm(macros.get(f, ''))
        at = 0
        for snip in snippets:
            i = text.find(norm(snip), at)
            if i < 0:
                errors.append(f'{f}: does not have, in order: {snip}')
                break
            at = i + len(norm(snip))

    # 2. Direct event calls of each glue function, on the harness's state.
    ev_call = re.compile(r'(?:\b(?:m|watched_m|watched_k|watched_v1)::)(' + '|'.join(EVENT_FNS)
                         + r')\s*\(\s*([^,)]*)')

    def direct_events(body, name):
        out = []
        for m in ev_call.finditer(body):
            if m.group(2).replace(' ', '').startswith('&mutf.sim'):
                continue
            kind = EVENT_FNS[m.group(1)]
            # The keep's new borrow, where its logic is still in the glue.
            if name in KEEP_WRAPPERS and kind == 'retag':
                kind = 'keep'
            out.append((kind, m.start()))
        return out

    applies = {}
    for name, bodies in glue.items():
        for body in bodies:
            for kind, pos in direct_events(body, name):
                applies.setdefault(name, set()).add(kind)

    # The tag-table monitor's events, which no action may reach while the watched-tag monitor
    # is the one checked.
    table_call = re.compile(r'(?<![:\w])(' + '|'.join(TABLE_EVENTS) + r')\s*\(')
    table_applies = {name for name, bodies in glue.items()
                     if any(table_call.search(b) for b in bodies)}

    # 3. Every function that applies an event is a reviewed wrapper, with its hooks.
    for name, kinds in sorted(applies.items()):
        if name not in WRAPPERS:
            errors.append(f'library: {name} applies {sorted(kinds)} events to the monitor and is '
                          'no reviewed wrapper (WRAPPERS)')
            continue
        allowed, before, after = WRAPPERS[name]
        if not kinds <= allowed:
            errors.append(f'library: wrapper {name} applies {sorted(kinds - allowed)} events, '
                          f'reviewed for {sorted(allowed)} only')
        for body in glue[name]:
            evs = direct_events(body, name)
            if not evs:
                continue
            first = min(p for _, p in evs)
            last = max(p for _, p in evs)
            for hook in before:
                k = body.find(hook)
                if k < 0 or k > first:
                    errors.append(f'library: wrapper {name} does not call {hook.rstrip("()")} '
                                  'before the event')
            for hook in after:
                k = body.rfind(hook)
                if k < last:
                    errors.append(f'library: wrapper {name} does not call {hook.rstrip("()")} '
                                  'after the event')
    for name in WRAPPERS:
        if name not in applies:
            errors.append(f'library: the reviewed wrapper {name} applies no event (renamed or '
                          'moved?): update WRAPPERS')

    # Reachability in the glue: the kinds of the events a function applies, through the glue
    # functions it calls by name.
    call_name = re.compile(r'(?<![:\w])([a-z_][a-z0-9_]*)\s*(?:::<[^>]*>)?\s*\(')
    reach_memo = {}

    def reach(name, seen=()):
        if name in reach_memo:
            return reach_memo[name]
        if name in seen or name not in glue:
            return set()
        kinds = set(applies.get(name, set()))
        for body in glue[name]:
            for m in call_name.finditer(body):
                callee = m.group(1)
                if callee != name and callee in glue:
                    kinds |= reach(callee, seen + (name,))
        reach_memo[name] = kinds
        return kinds

    treach_memo = {}

    def treach(name, seen=()):
        """Whether `name` reaches an event of the tag-table monitor through the glue."""
        if name in treach_memo:
            return treach_memo[name]
        if name in seen or name not in glue:
            return False
        out = name in table_applies
        for body in glue[name]:
            for m in call_name.finditer(body):
                callee = m.group(1)
                if not out and callee != name and callee in glue:
                    out = treach(callee, seen + (name,))
        treach_memo[name] = out
        return out

    # 1. The lowering of actions.
    wm = re.search(r'const WATCHED_MODELS[^=]*=\s*\[(.*?)\];', ca, re.S)
    if not wm:
        errors.append('check_aliasing.rs: no WATCHED_MODELS table')
        return
    remap = dict(re.findall(r'\(\s*KaniModel::(\w+)\s*,\s*KaniModel::(\w+)\s*\)', wm.group(1)))
    for table, watched in remap.items():
        for mdl in (table, watched):
            if mdl not in marker:
                errors.append(f'kani_functions.rs: no marker for KaniModel::{mdl}')
            elif marker[mdl] not in fn_of_marker:
                errors.append(f'library: no function with the marker {marker[mdl]}')
    wmon = re.search(r'pub fn watched_monitor\([^)]*\)\s*->\s*bool\s*\{([^}]*)\}', ca)
    if not wmon or 'footprints_enabled(queries)' not in wmon.group(1):
        errors.append('check_aliasing.rs: watched_monitor does not select the watched-tag '
                      'monitor whenever footprints are enabled')
    if not re.search(r'select_monitor\(\s*queries\.kani_functions\(\)\.clone\(\),\s*'
                     r'check_aliasing::watched_monitor\(queries\)', tmod):
        errors.append('transform/mod.rs: select_monitor is not called with watched_monitor')

    missing_fn = set()

    def kinds_of_model(mdl):
        res = remap.get(mdl, mdl)
        fns = fn_of_marker.get(marker.get(res, ''))
        if not fns:
            missing_fn.add(res)
            return set()
        out = set()
        for fn in fns:
            out |= reach(fn)
        return out

    def table_model(mdl):
        """Whether `mdl`, as the watched-tag monitor runs it, applies tag-table events."""
        res = remap.get(mdl, mdl)
        return any(treach(fn) for fn in fn_of_marker.get(marker.get(res, ''), set()))

    methods = {}
    for name, start, body in functions(ca):
        methods.setdefault(name, []).append((start, body))
    ins = methods.get('insert')
    if not ins or len(ins) != 1:
        errors.append('check_aliasing.rs: expected exactly one `fn insert` (the lowering)')
        return
    ins_start, ins_body = ins[0]
    heads = list(re.finditer(r'\n {12}Action::(\w+)\b', ins_body))
    arms = {}
    for i, h in enumerate(heads):
        end = heads[i + 1].start() if i + 1 < len(heads) else len(ins_body)
        seg = ins_body[h.end():end]
        k = seg.find('=>')
        arms.setdefault(h.group(1), []).append(seg[k + 2:] if k >= 0 else seg)

    meth_memo = {}

    def method_models(name, seen=()):
        """Models a method of the instrumentation calls, through the methods it calls."""
        if name in meth_memo:
            return meth_memo[name]
        if name in seen or name not in methods or name == 'insert':
            return set()
        out = set()
        for _, body in methods[name]:
            out |= set(re.findall(r'KaniModel::(\w+)', body))
            for callee in set(re.findall(r'self\.([a-z_][a-z0-9_]*)\s*\(', body)):
                out |= method_models(callee, seen + (name,))
        meth_memo[name] = out
        return out

    arm_memo = {}

    def arm_models(action, seen=()):
        if action in arm_memo:
            return arm_memo[action]
        if action in seen:
            return set()
        out = set()
        for seg in arms.get(action, []):
            out |= set(re.findall(r'KaniModel::(\w+)', seg))
            for callee in set(re.findall(r'self\.([a-z_][a-z0-9_]*)\s*\(', seg)):
                out |= method_models(callee)
            if re.search(r'self\.insert\s*\(', seg):
                for again in set(re.findall(r'Action::(\w+)', seg)):
                    out |= arm_models(again, seen + (action,))
        arm_memo[action] = out
        return out

    # 4. Event actions reach their kinds; other actions reach none.
    report = []
    for action in sorted(arms):
        mdls = arm_models(action)
        kinds = set()
        for mdl in mdls:
            kinds |= kinds_of_model(mdl)
        report.append((action, sorted(kinds), sorted(mdls)))
        if action in EVENT_ACTIONS:
            missing = EVENT_ACTIONS[action] - kinds
            if missing:
                errors.append(f'check_aliasing.rs: Action::{action} reaches no wrapper for '
                              f'{sorted(missing)}: its events would be dropped')
            for mdl in mdls:
                if mdl in missing_fn or not fn_of_marker.get(marker.get(remap.get(mdl, mdl), '')):
                    errors.append(f'check_aliasing.rs: Action::{action} calls '
                                  f'KaniModel::{mdl}, which has no library function')
        elif kinds:
            errors.append(f'check_aliasing.rs: Action::{action} applies {sorted(kinds)} events '
                          'and is not reviewed as an event action (EVENT_ACTIONS)')
    for action in EVENT_ACTIONS:
        if action not in arms:
            errors.append(f'check_aliasing.rs: the event action {action} has no arm in insert '
                          '(renamed?): update EVENT_ACTIONS')
    # 5. No action runs the tag-table monitor's events.
    for action in sorted(arms):
        for mdl in sorted(arm_models(action)):
            if table_model(mdl):
                errors.append(f'check_aliasing.rs: Action::{action} calls KaniModel::{mdl}, '
                              'which runs the tag-table monitor: WATCHED_MODELS does not replace it')

    # 6. Model calls outside the lowering apply no event.
    lowered = set()

    def mark(name, seen=()):
        if name in seen or name not in methods:
            return
        lowered.add(name)
        for _, body in methods[name]:
            for callee in set(re.findall(r'self\.([a-z_][a-z0-9_]*)\s*\(', body)):
                mark(callee, seen + (name,))

    for segs in arms.values():
        for seg in segs:
            for callee in set(re.findall(r'self\.([a-z_][a-z0-9_]*)\s*\(', seg)):
                mark(callee)
    for name, defs in methods.items():
        if name == 'insert' or name in lowered:
            continue
        for _, body in defs:
            for mdl in set(re.findall(r'KaniModel::(\w+)', body)):
                if table_model(mdl):
                    errors.append(f'check_aliasing.rs: {name} calls KaniModel::{mdl}, which runs '
                                  'the tag-table monitor: WATCHED_MODELS does not replace it')
                kinds = kinds_of_model(mdl)
                if kinds:
                    errors.append(f'check_aliasing.rs: {name} calls KaniModel::{mdl}, which '
                                  f'applies {sorted(kinds)} events outside the lowering of '
                                  'actions')
    return report


if __name__ == '__main__':
    if len(sys.argv) >= 2 and sys.argv[1] == '--limits':
        print(LIMITS)
        sys.exit(0)
    if len(sys.argv) < 2:
        print(__doc__)
        sys.exit(2)
    errs = []
    rep = main(sys.argv[1], errs) or []
    if '-v' in sys.argv:
        for action, kinds, mdls in rep:
            print(f'{action:18} {",".join(kinds) or "-":22} {" ".join(mdls)}')
    for e in errs:
        print('ERROR', e)
    print(f'{len(errs)} error(s); {sum(1 for _, k, _ in rep if k)} event actions of {len(rep)}')
    sys.exit(1 if errs else 0)
