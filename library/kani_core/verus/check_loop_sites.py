#!/usr/bin/env python3
"""Check, on the source, the sites that the ungated mode's loops and `kani::alias` predicates rest
on: the premises of the loop theorems and of `theorem_alias_head` that no proof reads (the
script-based test `aliasing_loop_sites` runs this). Rule numbers 301 to 399.

usage: check_loop_sites.py <kani repository root>

The ungated mode passes the gate of a footprint whose function, or a function it calls, runs a
loop with a contract. The loop theorems (theorems 27 to 31, `theorem_loop_head_complete`, the
latch theorems and `theorem_loop_end_link`) carry the checks of the proof's run through CBMC's
encoding of the loop to the real body, given that Kani's own state is not part of what CBMC
havocs at the loop's head, that the head keeps the proof's snapshot, that the proof's marks are
outside the body's loops, and that proofs encode loops as every other run does. The predicates of
`kani::alias` in a loop invariant rest on their evaluation contexts, on the latch that checks them
and on where they read their tags. A plausible edit of any of these sites can break a premise;
this script pins them:

Kani's state outside the loop's havoc. CBMC havocs the targets of a loop's
`loop_modifies` clause (user places) or the write set it infers from the writes of the loop's body,
inlining the functions it calls but those whose goto names have the `__VERIFIER_` prefix.
 301. Every `static mut` of the model's glue (`aliasing.rs`, `aliasing_watched.rs`,
      `aliasing_footprint.rs`) is private, so only the model's own functions name it; no function
      of the glue returns a reference or a raw pointer, so none hands one out; the monitors'
      files define no static at all. Every static of `kani_core` with a marker of the checks'
      state is in the glue.
 302. The glue's macros are expanded only inside `mod aliasing` of `kani_lib!` (both versions),
      the module `is_aliasing_model_module` recognizes, and the monitors' macros only inside the
      glue (nested modules of it).
 303. Every function of that module, or of a module nested in it, gets the `__VERIFIER_kani_aliasing_`
      prefix (`goto_function_name`, with `is_aliasing_model`'s walk over every enclosing module), and
      codegen names functions and their calls by `goto_function_name`.
 304. The glue calls nothing outside the model but an allow-list of Kani hooks (which codegen
      replaces), Kani's intrinsics of `mem` (likewise, or the size models, which get the prefix
      too; `is_read_only_object` among them), `core::intrinsics`, the constant functions
      `core::mem::size_of` and `core::ptr::null`, and the raw pointers' `wrapping_add` and
      `is_null`. None of these writes memory but the havoc of the statics (`mem::havoc_statics`),
      a hook whose goto function DFCC does not instrument (`__VERIFIER_kani_havoc_statics`: DFCC
      skips the functions with the `__VERIFIER` prefix), and which writes only the program's
      statics: it skips the constants, the `__CPROVER` names and the statics that carry the checks'
      state markers (`CHECKS_STATE_MARKERS`). Its only caller is `watched_fp_enter`, at the proof's
      top-level call (depth 0), which rule 8 of `check_item_kind_sites.py` pins; this rule does
      not. Any other path into `core`, `std`, `alloc` or the rest of the library, and any other
      method call, fails.
The head keeps the snapshot.
 305. The functions that the loops' lowering calls (each `KaniModel` of a loop or of an
      invariant that `check_aliasing.rs` names, by its `fn_marker`) and the glue functions they
      call (by name, a negated call `!name(..)` too) write, of the footprint state, only the fields of the loop and of the predicates'
      evaluation (`lc_fill`, `lc_anc`, `loop_havocked`, `alias_busy`, `alias_ctx`, `alias_fail`,
      `alias_undecided`), its `after_call` only through `watched_fp_after_call_touch` (which only
      sets `touched`), and of the statics only `WATCHED_PAST_LOOP_HEAD`, `WATCHED_POISON`,
      `WATCHED_V1_LOST` and the report label `WATCHED_ALARM_LABEL` (no state of the monitor: which of
      a check's assertions, one per label, fails), which only `watched_alarm_loop_label` writes,
      raising 0 to the loop's label; never `m1`, `sim`, `pk_*`, `sk_*`, `begun`, `depth`, `freed` or
      any other field, and they never pass the state whole. Default: any other write or use of the
      state fails.
The proof's marks are outside the body's loops.
 306. `kani::internal::footprint_mark` is emitted only by `mark` (`footprint.rs`), which only
      `check.rs`, `replace.rs` and `footprint.rs` call; in `check.rs` the body sits between mark 1
      and the mark of the kept pointers (`#kept_begin`, `MARK_KEPT`) and the kept pointers
      (`#kept`), which come before mark 8 and mark 2.
The same loop encoding in proofs.
 307. The lowering of the loops' actions (`LoopRoots`, `LoopEntry`, `LoopHead`, `LoopUsable`,
      `LoopLatch`, `FpLoopMasks`, `FpInvariant*`, `FpLoopSetMasks`, `FpLoopConsistent`,
      `ForgetAll`, `ForgetObjects`, `SetTags`, `SaveLoopPtrs`, `insert_fp_loop`), their emission in
      `run` (from the latch's register call through the entries and the heads) and every method it calls
      read nothing of a footprint's phase, depth, stub, proof or harness, nor any footprint field of
      the instrumenter or mode flag: only whether footprints are on in the unit (`self.fp.enabled`),
      and at an invariant's capture the escape bit's store of the ungated mode. In the glue, the
      loop functions read the depth only for the post-mode touch and in the plain head's one
      exposure line (`!fp_in_proof()`: in a proof every exposure into the tracked allocation fails
      as undecided, so no passing iteration exposes), and the only footprint rule at a loop's head
      is `watched_fp_loop_begin`'s fail-closed after a stub (`f.ungated & f.stubbed`), with no depth
      in it.
 308. The loop theorems' premise that evaluating a loop contract's clauses changes no state and cuts no
      execution: every instrumented body computes `loop_contract_effects` and, in a unit where a
      panic may end an execution without a failure (`panic_not_failure`: a harness that expects a
      panic, permitted panics, `--prove-safety-only`), `loop_contract_present` first,
      unconditionally, and fails closed at its entry where either holds
      (`MSG_LOOP_CONTRACT_EFFECT`, the reason's `loop_contract_message`: a clause's panic would end
      the execution without a failure);
      `check_count_sites.py` still pins the walks themselves (its rule 17: `loop_contract_effects`,
      `loop_contract_present`, `is_alias_predicate`).
The head's choices (`theorem_loop_head_complete`): its view is any one consistent with the
loop's start.
 309. The glue calls the Verus-checked head functions (`watched_fp_loop_w`, `watched_fp_loop_tag`,
      `watched_fp_loop_fill`, each monitor's `watched_loop_head`) at one site each, with free
      choices (`any_raw`, the plain head's exposure choice with the line of rule 307) and assumes
      their `ok`; `watched_fp_loop_begin` is that call after the fail-closed after a stub, whole.
      The loop functions assume nothing else but the loop clauses (the carried pointers' `known` and
      `usable`, `FpLoopConsistent`, the relations clause, `LoopUsable`, the invariant), each only
      in its head branch, where the latch's branch checks it (`LoopUsable`'s latch result is masked
      only after an earlier report of the run, with pruning or poisoning, and that run fails
      already). The exposure line's premise: every
      raw pointer the program exposes reaches the exposure's model, which records it first in the
      footprint state (`check_total_sites.py`, rule 4) and fails as undecided inside a proof.
 310. When the head assumes the invariant's clauses: `watched_fp_inv_begin`, `_entry`, `_head`,
      `_assume` and `_latch`, whole: the entry's clauses hold only where none failed or was
      undecided, the head assumes them only where they held there or an iteration ended, its
      assumption of the invariant follows, every latch reports its clauses and the first one the
      entry's failures; the states and codes are distinct bits.
 333. The head's order in its action list: the forget; the carried head (`watched_fp_loop_begin`,
      then each tag); the roots' masks; `LoopHead`; the fill, then the carried clauses and the
      relations clause; `FpLoopConsistent`; `SetTags`; `LoopUsable`; the invariant's registers and
      `FpInvariantAssume`. Only the begin writes `lc_fill` and `lc_anc` (and the harness's start),
      only the loop's entry the snapshot.
 335. The loop clauses' premise (1): a loop's live tracked pointers split by the written set (rule 331) into
      carried and fixed ones; a fixed pointer's key is the start's at every head and latch;
      `LoopUsable` takes only pointers the loop does not reassign; inline assembly, which could
      write a local outside the written set, stops the path.
 336. The loop clauses' premise (2): the relations' mask is the start's filled slots (with `W` only between
      two carried pointers), `fp_loop_consistent`'s filled slots and holders are the start's, and
      its masks are the ones the loop's entry records. The clause functions (`fp_loop_rel`,
      `fp_loop_consistent`, `watched_fp_loop_key`) are the monitor's, whole, and the glue's models
      pass them the state where the loop started as `e`.
 338. The loop clauses' premise (3) with the exposure slots: the loop clauses read only `W` and
      `T`: `watched_fp_usable` (the carried pointers' `usable`, `usable_rd`, `usable_wr`), whole,
      masks the slots above the tag with 3, `fp_loop_rel` the start's filled slots, and
      `fp_loop_consistent` its filled slots and the holders' slots; the glue calls
      `watched_fp_usable` only from the loop clause and the two predicates.
 340. The loop clauses' premise (4), the first head meets `FpLoopConsistent`: the loop's entry is
      `LoopEntry` (the snapshot), `SaveLoopPtrs`, `FpLoop { Entry }`, the roots recorded for the
      snapshot, `FpLoopMasks`, then each carried root's `FpLoopConsistent` with `check` (so the
      premise is also checked where the loop starts, rule 342), in that order with nothing between;
      `LoopEntry` only copies the state, `SaveLoopPtrs` writes only its ghost locals,
      `FpLoop { Entry }` only its codes, keys and held relations (with read-only models), and the
      roots only the fold's masks; every `FpLoopConsistent` takes its tag, pointer, kind and `exact`
      from the same roots and reads the entry's masks; the fold (`watched_aliasing_loop_roots`,
      `_root_tag`, `_root_ptr`, `_root_range`, `_root_object`, with `watched_loop_root_below`) and
      `watched_fp_loop_masks`, whole.
 339. `on_path` and `above` read the slots through `watched_fp_on_path` and `watched_fp_above`,
      whole, which read only `W` and `T` (as rule 338 asks): `fp_alias_value` calls each once and reads
      no field of the monitor's state and no slot mask itself.
The predicates' polarity.
 311. `fp_alias` fails as unsupported outside an invariant (`ALIAS_CTX_OUTSIDE`), returns true for
      the loop contract's own evaluations (`ALIAS_CTX_IGNORE`), records a false clause and an
      undecided one where it checks (`ALIAS_CTX_CHECK`), assumes at the head (`ALIAS_CTX_ASSUME`)
      only that a clause other than `known` is not false, and fails closed in any other context; the context is only ever set to one of the four
      constants; a nested evaluation fails as unsupported (`watched_fp_inv_begin` and
      `watched_fp_inv_head` test `alias_busy`).
Every latch checks.
 312. A loop's only back edge is the latch of the loop contract's register call: every other edge
      into the head from inside the loop fails as unsupported (`MSG_LOOP_BACK_EDGE`); the latch's
      actions are `LoopLatch` and, for an invariant that uses the predicates, `FpInvariantLatch`;
      `FpInvariantEntry` goes where the loop starts and `FpInvariantAssume` at the head; the latch's
      lowering reports the entry's failures, the step's and the undecided ones. Every check of the
      latch runs before its register call (whose jump to the head ends the step case), in the
      order `LoopLatch`, the invariant's registers, `LoopUsable`, the carried pointers' latch,
      `FpInvariantLatch` (which reads the registers).
The predicates read the view's slots and bits.
 313. Each predicate reads its pointer's tag from the checks' tag store at the captured variable
      (`aliasing_load_tag`), decides only in the instance that tracks the pointer's allocation at a
      byte it describes (`ALIAS_OTHER` otherwise), and leaves a tag of another tree undecided; the
      predicates' trait is sealed. The calls that rule 17 leaves out of an invariant's effects
      (`is_alias_predicate`) are exactly the five predicates, which are exactly the library's
      `kani::alias` functions.
 330. What the predicates mean (`lemma_clause_view`): `fp_alias_value`, `fp_alias_tag`,
      `fp_alias_range` and the five predicates, whole, with their kinds and values: each is a
      statement about every filled slot above the pointer (`on_path` universal, `usable_wr` the
      write's), decided only at a byte of its pointee and for a tag of the allocation's own tree.
The loop machinery that the ungated mode's loops rely on.
 331. The loop detection is the marker of the register function that the loop macro defines, with
      `-Z loop-contracts` (without it CBMC does not apply the contract, and the loop runs
      unwound), and a loop's written set takes its assignments and call destinations (not writes
      through a pointer) and the loop modifies targets.
Kani's state outside the loop's havoc, for every function of the model.
 332. The glue and the monitors hold no closure, no function nested in another and no method
      (their impls have constants only): every function of the model is a free item of a module,
      which `is_aliasing_model` gives the prefix.
The modifies wrapper's references to whole arguments (loops in the proof of a footprint).
 343. A loop's roots read an argument through the modifies wrapper's reference to it as the value
      the argument has at the loop's head, and take a pointer that the body copies from the
      argument through it for the argument's own (exact uses): the roots are the same at every
      head only if no code of the loop writes the argument, which the compiler checks on the
      wrapper's body rather than assumes, and a root that is too narrow fails the latch's check.
      `whole_argument_captures` accepts exactly the immutable and the unique immutable borrows of
      a whole parameter binding of the function; `arg_capture_places` rules out every field when
      the environment is written, drops each field that `capture_writes` returns (with its
      copies) and computes the loads after that; `capture_writes` scans every block and counts as
      a write a mutating use of the argument's memory (an assignment, a call's destination, an
      output of inline assembly, a `SetDiscriminant`, a drop, `&mut`, `&raw mut`), a move of it,
      and, for a unique reference, a raw borrow of the argument or the reference (but a `&raw
      const` that nothing reads) and any copy or move of the reference outside the copies'
      assignments; an argument's place is the reference dereferenced once, with no dereference
      below; `loop_roots` takes a copy for an exact use only from `capture_load`, which needs the
      local among the loads and the tag loaded from that same place; the latch's lowering calls
      the latch model (`WatchedLoopLatch` with the watched-tag monitor) with the loop's snapshot
      and the four masks of the `common` local that the head's call assigns, and fails as
      undecided when it returns false, and the glue's latch (`watched_aliasing_loop_latch`, pinned
      whole) passes the four masks unchanged to the monitor's latch.
 334. The model's calls of functions DFCC instruments (rule 304's allow-list), which it makes without
      DFCC's write-set parameter: the hooks' generated bodies (`__kani_global_object`,
      `__kani_inert_object`, `__kani_idata_points_into`, `__kani_read_only_object`) only test object
      ids and return, so their
      results, which the gate reads, depend on their arguments alone, and DFCC adds no check or
      assumption to them that reads the missing write set.
The loop head's precision for writing loops (the head and latch, the roots, the carried roots'
clause).
 341. A Reserved slot with interior mutability that no write of the loop may be local to stays valid
      at the head, and the latch fails an iteration that disables it: `rim = e.interior & !e.active
      & !e.frozen & !may_activate`, read from the snapshot `e` only, the same term in the head and
      the latch of the three watched monitors (`watched_slot_loop_head` and
      `watched_slot_loop_latch` of v1 and k, `watched_loop_head` and `watched_loop_latch` of m on
      masks), with `valid = keep & e.valid & (v_valid | writer | local | rim)` and `lost = (writer |
      rim) & e.valid & !x.valid`. The six functions bind none of their inputs again and take none
      as `mut`, so `rim` reads the `may_activate` the caller passed (the latch's is the head's), and
      each latch's result is the pinned one, failing for `lost` whole: m's `(e.chosen & ((common &
      !keep) | lost | activated | inited) == 0) & (e.lost | !s.lost)`, v1's and k's `!e.chosen |
      ((!local | keep) & !lost & !activated & !inited)`, with `activated` as pinned.
 342. A written root whose every use is exact may activate only the slots above it, and the carried
      roots' clause takes the same rule, so the roots' `act` contains the clause's at every root
      (a narrower one would let the first head assume real runs away):
      `watched_aliasing_loop_root_tag` adds `below` for an exact root, every slot for the root tag
      and its `Cell` otherwise, `watched_holders(s, below)` else, and its fold is otherwise as
      before; `_root_ptr` and `_root_range` pass the flag on, and the tag-table monitor's roots
      take it and ignore it; `fp_loop_consistent`'s `act` is `below & 3` for an exact root, every
      slot for the root tag, `watched_holders(e, below & 3)` else; the glue passes the flag to it;
      the compiler passes every root call the `exact` of its element of the roots, gives each
      carried root's clause the `exact` of the same element, and `loop_roots` makes a carried
      pointer's root never exact. Neither the roots' lowering (but its loop over the roots) nor
      `_root_ptr` and `_root_range` bind `exact` again. Where a loop that carries pointers starts,
      after the masks are recorded, each carried root's clause is checked (`check` true, the
      latch's message): a clause out of step with the roots then fails the loop there instead of
      the head assuming the real execution away; the head assumes the clauses (`check` false), the
      latch checks them.
The checks of a loop's clauses where the loop starts and where an iteration ends, at their
lowering, and the tests of every loop check.
 344. A pointer that the loop carries (`whole`: its tag local is in the loop's carried set) is a
      root at every byte its pointer reaches (`AliasingLoopRootPtr`): the roots' lowering takes the
      per-part ranges, and the pointee range of a reference or of a raw pointer whose every use is
      exact, only `if !whole`. `insert_fp_loop` checks where the loop starts and where an iteration
      ends (`check`: every place but the head's fill) each carried pointer's `known` (code 1) and
      `usable` (code 2) results and the relations clause, each with its message, and
      `FpLoopConsistent` with `check` checks its result (`MSG_LOOP_CARRIED_ROOTS`). The plain
      head (`watched_aliasing_loop_head`) returns the four masks it gave the monitors' heads,
      `(common, writers, actives, inits)`, which the latch checks.
 345. Every message of a loop check (`MSG_LOOP_*` and `MSG_INV_ALIAS_*` of the compiler,
      `MSG_FP_LOOP_UNGATED` of the glue) is expected by a test: a line of an expected file under
      `tests/expected` or `tests/script-based-pre` that is a prefix of the message, long enough to
      name no other one, or that contains it. The tests are written so that it is the only check
      that fails. Two checks that no program reaches are exempt: `MSG_LOOP_BACK_EDGE` (the loop
      contract transformation leaves no other edge back to a loop's head) and
      `MSG_INV_ALIAS_NO_CALL` (the standard library defines the closure traits and their methods).
Exit status 0 when every check holds."""
import os, re, sys

CA = 'kani-compiler/src/kani_middle/transform/check_aliasing.rs'
FN = 'kani-compiler/src/codegen_cprover_gotoc/codegen/function.rs'
OP = 'kani-compiler/src/codegen_cprover_gotoc/codegen/operand.rs'
SRC = 'library/kani_core/src'
GLUE = ['aliasing.rs', 'aliasing_watched.rs', 'aliasing_footprint.rs']
MONITORS = ['aliasing_monitor.rs', 'aliasing_watched_monitor.rs', 'aliasing_watched_monitor_k.rs',
            'aliasing_watched_monitor_m.rs', 'aliasing_footprint_monitor.rs']
MACROS = 'library/kani_macros/src/sysroot/contracts'


def functions(text):
    """(name, body) of every `fn` in `text`, by brace matching (comments and strings skipped)."""
    out = []
    for m in re.finditer(r'\bfn\s+([A-Za-z_][A-Za-z0-9_]*)', text):
        i = text.find('{', m.end())
        semi = text.find(';', m.end())
        if i < 0 or (0 <= semi < i):
            continue
        depth, j = 0, i
        while j < len(text):
            c = text[j]
            if text.startswith('//', j):
                j = text.find('\n', j)
                if j < 0:
                    break
                continue
            if c == '"':
                j += 1
                while j < len(text) and text[j] != '"':
                    j += 2 if text[j] == '\\' else 1
            elif c == '{':
                depth += 1
            elif c == '}':
                depth -= 1
                if depth == 0:
                    break
            j += 1
        out.append((m.group(1), text[m.start():i], text[i:j + 1], m.start()))
    return out


def code(body):
    """The text without comments, with whitespace collapsed."""
    return re.sub(r'\s+', ' ', re.sub(r'//[^\n]*', '', body))


def attrs_before(text, pos):
    """The attributes right before the item at `pos` (up to the previous item or blank line)."""
    start = text.rfind('\n\n', 0, pos)
    k = max(text.rfind('}', 0, pos), text.rfind(';', 0, pos))
    return text[max(start, k, 0):pos]


def block_at(text, start):
    """The text of the `{ ... }` block that opens at or after `start`."""
    i = text.find('{', start)
    if i < 0:
        return ''
    depth, j = 0, i
    while j < len(text):
        if text[j] == '{':
            depth += 1
        elif text[j] == '}':
            depth -= 1
            if depth == 0:
                return text[i:j + 1]
        j += 1
    return text[i:]


def c_fp_usable_calls(by_name):
    """The glue's functions that call `watched_fp_usable`, with how many calls each makes."""
    out = {}
    for name, lst in by_name.items():
        for f, sig, body, attrs in lst:
            k = body.count('watched_m::watched_fp_usable(')
            if k:
                out[name] = out.get(name, 0) + k
    return out


def rebound(body, names):
    """The names among `names` that `body` (normalized by `code`) binds again: in a `let` or `for`
    pattern, or as a closure parameter."""
    pats = [m.group(1) for m in re.finditer(r'\blet\s+(.*?)(?:=|;)', body)]
    pats += [m.group(1) for m in re.finditer(r'\bfor\s+(.*?)\s+in\b', body)]
    pats += [m.group(1) for m in re.finditer(r'(?:^|[=(,{]\s*|move\s+)\|([^|]*)\|', body)]
    return sorted({n for n in names for pat in pats if re.search(r'\b' + n + r'\b', pat)})


def params(sig):
    """The parameter names of the signature `sig`, and whether one is `mut`."""
    inner = sig[sig.find('(') + 1:sig.rfind(')')]
    names = re.findall(r'(?:^|,)\s*(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*:', inner)
    return names, bool(re.search(r'(?:^|,)\s*mut\s+[A-Za-z_]', inner))


def lfc_all(c_ca):
    """The lowering of `Action::FpLoopConsistent`, normalized."""
    i = c_ca.find('Action::FpLoopConsistent { snapshot, masks, tag_local, ptr, is_write, check, exact, } => {')
    return block_at(c_ca, i + 80) if i >= 0 else ''


def match_arm(text, head):
    """The body of the match arm that starts with `head` (up to its closing brace)."""
    i = text.find(head)
    if i < 0:
        return None
    return block_at(text, i + len(head) - 1)


def main(root):
    errors = []
    read = lambda p: open(os.path.join(root, p)).read()
    glue = {f: read(os.path.join(SRC, f)) for f in GLUE}
    glue_fns = {f: functions(t) for f, t in glue.items()}
    by_name = {}
    for f, fs in glue_fns.items():
        for name, sig, body, pos in fs:
            by_name.setdefault(name, []).append((f, sig, code(body), attrs_before(glue[f], pos)))

    # 301. The statics: private, in the glue, no pointer handed out.
    statics = set()
    for f, t in glue.items():
        for m in re.finditer(r'^\s*(pub(?:\([^)]*\))?\s+)?static\s+(mut\s+)?([A-Z_0-9]+)\s*:', t, re.M):
            if m.group(1):
                errors.append(f'{f}: the static {m.group(3)} is public (rule 301)')
            if not m.group(2):
                errors.append(f'{f}: the static {m.group(3)} is not `static mut`, which the rule '
                              'does not classify (rule 301)')
            statics.add(m.group(3))
    for f in MONITORS:
        t = read(os.path.join(SRC, f))
        if re.search(r'\bstatic\s+(mut\s+)?[A-Z_]', code(t)):
            errors.append(f'{f}: a monitor defines a static (rule 301)')
        for s in statics:
            if re.search(r'\b' + s + r'\b', code(t)):
                errors.append(f'{f}: a monitor names the static {s} (rule 301)')
    marked = re.compile(r'fn_marker = "(KaniAliasingState|KaniAliasingCallState|KaniAliasingWatchedState)"')
    for f in sorted(os.listdir(os.path.join(root, SRC))):
        if not f.endswith('.rs') or f in GLUE:
            continue
        if marked.search(read(os.path.join(SRC, f))):
            errors.append(f'{f}: a static with a marker of the aliasing checks\' state outside '
                          'the glue (rule 301)')
    for f, fs in glue_fns.items():
        for name, sig, body, pos in fs:
            ret = sig.split('->', 1)[1] if '->' in sig else ''
            if re.search(r'[&*]', re.sub(r'\b(?:where)\b.*', '', ret)):
                errors.append(f'{f}: {name} returns a reference or a raw pointer (rule 301)')

    # 302. Where the glue's macros expand.
    lib = read(os.path.join(SRC, 'lib.rs'))
    glue_macros = ['kani_aliasing', 'kani_aliasing_watched', 'kani_aliasing_footprint']
    for mac in glue_macros:
        sites = [m.start() for m in re.finditer(r'kani_core::' + mac + r'!\(', lib)]
        if len(sites) != 2:
            errors.append(f'lib.rs: {mac}! is expanded {len(sites)} times, not twice (rule 302)')
        for s in sites:
            opener = lib.rfind('mod aliasing {', 0, s)
            if opener < 0 or s > opener + len(block_at(lib, opener)):
                errors.append(f'lib.rs: an expansion of {mac}! outside `mod aliasing` (rule 302)')
    for f in sorted(os.listdir(os.path.join(root, SRC))):
        if not f.endswith('.rs') or f == 'lib.rs':
            continue
        t = code(read(os.path.join(SRC, f)))
        for mac in glue_macros:
            if re.search(r'kani_core::' + mac + r'!\(', t):
                errors.append(f'{f}: expands {mac}! (rule 302)')
        for mf in MONITORS:
            mac = re.search(r'macro_rules!\s+(\w+)', read(os.path.join(SRC, mf))).group(1)
            if f not in GLUE and re.search(r'kani_core::' + mac + r'!\(', t):
                errors.append(f'{f}: expands the monitor macro {mac}! outside the glue (rule 302)')
    ca = read(CA)
    if not re.search(r'fn is_aliasing_model_module\(tcx: TyCtxt, module: rustc_span::def_id::DefId\) -> bool \{ is_kani_model_module\(tcx, module, "aliasing", "KaniAliasingState"\) \}',
                     code(ca)):
        errors.append('check_aliasing.rs: is_aliasing_model_module is not the module `aliasing` with '
                      'the state marked KaniAliasingState (rule 302)')

    # 303. The goto names of the model's functions.
    m = re.search(r'pub fn goto_function_name\(instance: Instance, aliasing_checks: bool\) -> String \{(.*?)\n\}', ca, re.S)
    gfn = code(m.group(1)) if m else ''
    if not re.fullmatch(r'let name = instance\.mangled_name\(\); if aliasing_checks && \(is_aliasing_model\(instance\) \|\| is_size_model\(instance\)\) && !name\.starts_with\("__VERIFIER"\) \{ format!\("__VERIFIER_kani_aliasing_\{name\}"\) \} else \{ name \}', gfn.strip()):
        errors.append('check_aliasing.rs: goto_function_name does not give every function of the '
                      'model the `__VERIFIER_kani_aliasing_` prefix (rule 303)')
    m = re.search(r'pub fn is_aliasing_model\(instance: Instance\) -> bool \{(.*?)\n\}', ca, re.S)
    iam = code(m.group(1)) if m else ''
    for e, what in [
        (r'if !matches!\(instance\.kind, InstanceKind::Item\) \{ return false; \}', 'items only'),
        (r'if tcx\.def_kind\(def_id\) != DefKind::Fn \{ return false; \}', 'functions only'),
        (r'let mut parent = tcx\.opt_parent\(def_id\); while let Some\(module\) = parent \{ if tcx\.def_kind\(module\) != DefKind::Mod \{ return false; \} if is_aliasing_model_module\(tcx, module\) \{ return true; \} parent = tcx\.opt_parent\(module\); \} false',
         'the walk over every enclosing module'),
    ]:
        if not re.search(e, iam):
            errors.append(f'check_aliasing.rs: is_aliasing_model lacks {what} (rule 303)')
    fn_rs = code(read(FN))
    op_rs = code(read(OP))
    if not re.search(r'pub fn goto_function_name\(&self, instance: Instance\) -> String \{ check_aliasing::goto_function_name\( instance, self\.queries\.args\(\)\.ub_check\.contains\(&ExtraChecks::Aliasing\),? ?\) \}', fn_rs):
        errors.append('function.rs: GotocCtx::goto_function_name is not check_aliasing\'s with '
                      'the aliasing checks\' flag (rule 303)')
    if len(re.findall(r'self\.goto_function_name\(instance\)', fn_rs)) < 6:
        errors.append('function.rs: codegen no longer names the declared and defined functions '
                      'by goto_function_name (rule 303)')
    if 'let func = self.goto_function_name(instance);' not in op_rs:
        errors.append('operand.rs: a call\'s function is not named by goto_function_name (rule 303)')

    # 304. What the glue calls outside the model.
    hooks = {'assume', 'any_raw', 'unsupported', 'assert', 'safety_check_no_assume', 'cover'}
    mem = {'pointer_object', 'pointer_offset', 'checked_size_of_raw', 'is_allocated',
           'is_global_object', 'has_valid_value', 'is_inert_object', 'idata_points_into',
           'is_read_only_object',
           # The havoc of the statics at the proof's top-level call (`watched_fp_enter`): a hook
           # whose goto function DFCC does not instrument, which writes only the program's statics.
           'havoc_statics'}
    core_ok = re.compile(r'core::intrinsics::\w+|core::mem::size_of::|core::ptr::null(?:_mut)?\b|'
                         r'core::ptr::NonNull\b|core::marker::\w+')
    lib_fns = {n: a for n, s, b, p in functions(lib) for a in [attrs_before(lib, p)]}
    for h in sorted(hooks):
        a = lib_fns.get(h)
        if a is None or not re.search(r'kanitool::fn_marker = "\w+Hook"', a):
            errors.append(f'lib.rs: {h}, which the glue calls, is not a Kani hook (rule 304)')
    mem_rs = read(os.path.join(SRC, 'mem.rs'))
    mem_fns = {n: attrs_before(mem_rs, p) + s for n, s, b, p in functions(mem_rs)}
    for n in sorted(mem):
        a = mem_fns.get(n)
        if a is None or not re.search(r'kanitool::fn_marker = "\w+(?:Intrinsic|Model|Hook)"', a):
            errors.append(f'mem.rs: {n}, which the glue calls, is not a Kani intrinsic, hook or '
                          'model (rule 304)')
    for f, t in glue.items():
        c = code(t)
        for m in re.finditer(r'\bsuper::(?:mem::)?(\w+)\s*(?:::<[^>]*>)?\(', c):
            n = m.group(1)
            if n not in hooks and n not in mem:
                errors.append(f'{f}: calls super::{n}, outside the allow-list (rule 304)')
        for m in re.finditer(r'\bsuper::mem::(\w+)\s*(?:::<[^>]*>)?\(', c):
            if m.group(1) not in mem:
                errors.append(f'{f}: calls super::mem::{m.group(1)}, outside the allow-list (rule 304)')
        for m in re.finditer(r'\b(?:core|std|alloc)::[\w:]+', c):
            if not core_ok.match(m.group(0)):
                errors.append(f'{f}: names {m.group(0)}, outside the allow-list (rule 304)')
        for m in re.finditer(r'\.([a-z_][a-z0-9_]*)\s*(?:::<[^>]*>)?\(', c):
            if m.group(1) not in ('wrapping_add', 'is_null'):
                errors.append(f'{f}: calls the method {m.group(1)}, outside the allow-list (rule 304)')
        if re.search(r'\bcrate::', c):
            errors.append(f'{f}: names a path of the crate outside the model (rule 304)')

    # 305. What the loop functions write.
    models = sorted(set(re.findall(r'KaniModel::((?:Watched|Aliasing)(?:Fp)?(?:Loop|Inv)[A-Za-z]*)\b', ca)))
    roots = []
    for mdl in models:
        found = [n for n, lst in by_name.items() for f, s, b, a in lst
                 if f'fn_marker = "{mdl}Model"' in a]
        if len(found) != 1:
            errors.append(f'the loop model {mdl} has {len(found)} functions in the glue (rule 305)')
        roots += found
    closure, work = set(), list(roots)
    while work:
        n = work.pop()
        if n in closure:
            continue
        closure.add(n)
        for f, s, b, a in by_name.get(n, []):
            # Every call by name, a negated one (`!name(..)`) too; a macro (`name!(..)`) never
            # matches, since its `!` comes before the parenthesis.
            for m in re.finditer(r'(?<![\w:.])([a-z_][a-z0-9_]*)\s*(?:::<[^>]*>)?\(', b):
                if m.group(1) in by_name and m.group(1) != n:
                    work.append(m.group(1))
    if len(roots) < 30:
        errors.append(f'only {len(roots)} loop models found (rule 305)')
    allowed_fields = {'lc_fill', 'lc_anc', 'loop_havocked', 'alias_busy', 'alias_ctx', 'alias_fail',
                      'alias_undecided'}
    # `WATCHED_ALARM_LABEL` names the over-approximation a report is computed under: which of the
    # unit's assertions of a check, one per label, fails for a violation (`ALARM_LABELS`); it is no
    # state of the monitor. The loop functions only raise it from 0 to the loop's label.
    allowed_statics = {'WATCHED_PAST_LOOP_HEAD', 'WATCHED_POISON', 'WATCHED_V1_LOST', 'WATCHED_ALARM_LABEL'}
    for n in sorted(closure):
        for f, s_, b, a in by_name.get(n, []):
            if re.search(r'\bWATCHED_ALARM_LABEL\b\s*(?:[|&+\-^*]?=)(?!=)', b) and (n != 'watched_alarm_loop_label' or
                    b.strip() != '{ if unsafe { WATCHED_ALARM_LABEL } == 0 { unsafe { WATCHED_ALARM_LABEL = 1 }; } }'):
                errors.append(f'{f}: {n} writes the report label other than raising 0 to the loop\'s (rule 305)')
    fp_statics = {s for s in statics if s.startswith('WATCHED_FP')}
    for n in sorted(closure):
        for f, s, b, a in by_name.get(n, []):
            names = set(re.findall(r'let (?:mut )?(\w+) = wfp!\(\);', b))
            # Every use of the state: a variable bound to `wfp!()`, or `wfp!()` itself.
            for v in sorted(names) + ['wfp!()']:
                vv = re.escape(v) if v == 'wfp!()' else r'\b' + re.escape(v) + r'\b'
                for m in re.finditer(vv, b):
                    rest = b[m.end():]
                    before = b[max(0, m.start() - 8):m.start()]
                    if v != 'wfp!()' and re.search(r'let (?:mut )?$', before):
                        continue
                    if v == 'wfp!()' and re.search(r'let (?:mut )?\w+ = $', b[max(0, m.start() - 24):m.start()]):
                        continue
                    fm = re.match(r'\.(\w+)', rest)
                    if not fm:
                        errors.append(f'{f}: {n} uses the footprint state whole ({v}) (rule 305)')
                        continue
                    field = fm.group(1)
                    tail = rest[fm.end():]
                    tail = re.sub(r'^(\[[^\]]*\])+', '', tail)
                    assigned = re.match(r'\s*(?:\.\w+)*\s*(?:[|&+\-^*]?=)(?!=)', tail)
                    borrowed = before.endswith('&mut ')
                    if not (assigned or borrowed):
                        continue
                    if field in allowed_fields:
                        continue
                    if field == 'after_call' and borrowed and \
                            re.search(r'watched_m::watched_fp_after_call_touch\(&mut ' + re.escape(v) + r'\.after_call, ' + re.escape(v) + r'\.depth\)', b):
                        continue
                    errors.append(f'{f}: {n} writes the footprint state\'s {field} (rule 305)')
            for st in sorted(statics - allowed_statics):
                if re.search(r'\b' + st + r'\b\s*(?:\.\w+)*\s*(?:[|&+\-^*]?=)(?!=)', b) or \
                        re.search(r'\*\(&raw mut ' + st + r'\)', b) or re.search(r'&mut \*?\(?&?(?:raw mut )?' + st + r'\b', b):
                    errors.append(f'{f}: {n} writes the static {st} (rule 305)')
            # The call state: the loops' masks; its tag store's epoch only by the step that
            # forgets every stored tag (`aliasing_forget_all`).
            for mac in ('wfp_calls!', 'wcalls!', 'calls!'):
                for wm in re.finditer(r'(?<![\w])' + re.escape(mac) + r'\(\s*(\w+)\s*(?:[|&+\-^*]?=)(?!=)', b):
                    fld = wm.group(1)
                    if fld in ('loop_common', 'loop_writers', 'loop_actives', 'loop_inits'):
                        continue
                    # The tag table's exposure mask, which only its own head writes: footprints
                    # run the watched-tag monitor only (`watched_monitor`, pinned below).
                    if fld == 'tracked_exposed' and f == 'aliasing.rs':
                        continue
                    if fld == 'generation' and n == 'aliasing_forget_all' and re.fullmatch(
                            r'\{ if calls!\(spec\) != 0 \{ return; \} calls!\(generation = watched_m::watched_epoch_next\(calls!\(generation\)\)\); \}', b.strip()):
                        continue
                    errors.append(f'{f}: {n} writes the call state\'s {fld} through {mac} (rule 305)')
            if re.search(r'(?<![\w])state!\(\)', b) and f != 'aliasing.rs':
                errors.append(f'{f}: {n} uses the tag table\'s state (rule 305)')
            if 'fp_after_call_touch' == n:
                if not re.fullmatch(r'\{ if fp_idle\(\) \{ return; \} let f = wfp!\(\); watched_m::watched_fp_after_call_touch\(&mut f\.after_call, f\.depth\); \}', b.strip()):
                    errors.append(f'{f}: fp_after_call_touch does more than the post mode\'s touch (rule 305)')
    if not re.search(r'pub fn watched_monitor\(queries: &QueryDb\) -> bool \{ footprints_enabled\(queries\) \|\| watched_env_monitor\(\) \}', code(ca)):
        errors.append('check_aliasing.rs: footprints may run the tag table, whose loop functions '
                      'rule 305 does not cover (rule 305)')
    mon = read(os.path.join(SRC, 'aliasing_footprint_monitor.rs'))
    touch = [b for nn, s, b, p in functions(mon) if nn == 'watched_fp_after_call_touch']
    if len(touch) != 1 or code(touch[0]).strip() != '{ w.touched = w.touched | (depth != 0); }':
        errors.append('aliasing_footprint_monitor.rs: watched_fp_after_call_touch does more than '
                      'set `touched` (rule 305)')

    # 306. The proof's marks.
    fp_macro = read(os.path.join(MACROS, 'footprint.rs'))
    if not re.search(r'pub fn mark\(phase: u8\) -> TokenStream2 \{ let phase = \w+::from\(phase\); quote!\(kani::internal::footprint_mark\(#phase\);\) \}',
                     code(fp_macro)) and not re.search(r'pub fn mark\(phase: u8\) -> TokenStream2 \{[^}]*quote!\(kani::internal::footprint_mark\(#phase\);\)[^}]*\}', code(fp_macro)):
        errors.append('footprint.rs: mark is not the call of kani::internal::footprint_mark (rule 306)')
    macro_dir = os.path.join(root, MACROS)
    for f in sorted(os.listdir(macro_dir)):
        if not f.endswith('.rs'):
            continue
        t = code(open(os.path.join(macro_dir, f)).read())
        n_calls = len(re.findall(r'(?<![\w:])mark\(', t)) - (1 if f == 'footprint.rs' else 0)
        if n_calls > 0 and f not in ('check.rs', 'replace.rs', 'footprint.rs'):
            errors.append(f'{f}: emits footprint marks (rule 306)')
        uses = len(re.findall(r'\bfootprint_mark\b', t))
        if f != 'footprint.rs' and uses:
            errors.append(f'{f}: names footprint_mark itself (rule 306)')
    for d in ('library/kani_macros/src',):
        for dirpath, _, files in os.walk(os.path.join(root, d)):
            for f in files:
                p = os.path.join(dirpath, f)
                if f.endswith('.rs') and os.path.dirname(p) != macro_dir and \
                        re.search(r'\bfootprint_mark\b|(?<![\w:])mark\(\d', code(open(p).read())):
                    errors.append(f'{os.path.relpath(p, root)}: emits footprint marks (rule 306)')
    chk = code(read(os.path.join(MACROS, 'check.rs')))
    m = re.search(r'let begin = mark\(0\);.*?let sim_end = mark\(1\); let kept_begin = \(footprint\.keeps > 0\)'
                  r'\.then\(\|\| mark\(MARK_KEPT\)\); let kept = footprint\.kept\(\);'
                  r' let keep_checks = \(footprint\.keeps > 0\)\.then\(\|\| mark\(8\)\); let check = mark\(2\);'
                  r' quote!\(\{ #stores_error #\(#assumes\)\* #begin #statics #prepass #frees #sources #sim #sim_end'
                  r' #\(#rest_of_body\)\* #kept_begin #kept #keep_checks #check #return_expr \}\)', chk)
    if not m:
        errors.append('check.rs: the body is not between mark 1 and the kept pointers, before marks '
                      '8 and 2 (rule 306)')
    if len(re.findall(r'#\(#rest_of_body\)\*', chk)) != 4 or len(re.findall(r'#kept\b', chk)) != 1 or \
            len(re.findall(r'#kept_begin\b', chk)) != 1:
        errors.append('check.rs: the check closures\' bodies are not emitted once each (rule 306)')

    # 307. No footprint condition in the loops' lowering.
    arms = ['Action::LoopRoots {', 'Action::LoopEntry {', 'Action::LoopHead {', 'Action::LoopUsable {',
            'Action::LoopLatch {', 'Action::FpLoopMasks {', 'Action::FpInvariantEntry {',
            'Action::FpInvariantAssume {', 'Action::FpInvariantLatch {', 'Action::FpLoopSetMasks {',
            'Action::FpLoopConsistent {', 'Action::ForgetObjects {', 'Action::SetTags {',
            'Action::SaveLoopPtrs {']
    lowering = block_at(ca, ca.find('fn insert(\n')) if 'fn insert(\n' in ca else ''
    # Any footprint condition: every field of the footprint context and the instrumenter's own
    # footprint fields (`self.fp`, `self.fp_status`, `self.fp_sep`, ...), the harness's flags, the
    # modes' flags (`footprints_ungated`, `footprints_should_panic`), a phase, a depth, a stub.
    bad = re.compile(r'self\.fp\w*|\.depth\b|\bphase\b|footprints_\w+|\bstub_args\b|FpStub|proof_unit|'
                     r'proof_harness|\.stub\b')
    def bad_in(text, allowed=()):
        t = code(text)
        for a in allowed:
            t = t.replace(a, '')
        return bad.search(t)
    for arm in arms:
        heads = [m.start() for m in re.finditer(re.escape(arm) + r'[^}]*\} => \{', lowering)]
        if len(heads) != 1:
            errors.append(f'check_aliasing.rs: {len(heads)} lowerings of {arm} (rule 307)')
            continue
        body = block_at(lowering, lowering.find('=> {', heads[0]) + 3)
        if bad_in(body):
            errors.append(f'check_aliasing.rs: the lowering of {arm} reads a footprint\'s phase, '
                          'depth, stub or proof (rule 307)')
    fa_arm = lowering.find('Action::ForgetAll | Action::ForgetContract => {')
    if fa_arm < 0 or lowering.count('Action::ForgetAll') != 1 or bad_in(block_at(lowering, fa_arm + 40)):
        errors.append('check_aliasing.rs: the lowering of ForgetAll reads a footprint\'s phase, depth, stub '
                      'or proof, or is not one arm (rule 307)')
    # The emission of the loops' actions in `run`: from the latch's register call through the
    # heads, and every method it calls, read no footprint condition but whether footprints are on
    # in the unit (`self.fp.enabled`, the same in proofs and at callers) and, at the capture of an
    # invariant's pointers, the escape bit's store in the ungated mode (`check_escape_sites.py`).
    run_i = ca.find('fn run(mut self, body: &mut MutableBody, is_harness: bool) {')
    em_s = ca.find('&& self.is_loop_contract_register(body, func)', run_i)
    # Through the entries' actions and the heads' placement, which follow the heads.
    em_e = ca.find('if self.pass.watched {', ca.find('heads.push((head, actions));', em_s))
    emission = ca[em_s:em_e] if run_i >= 0 and em_s >= 0 and em_e >= 0 else ''
    if 'for (pred, snapshot, carried) in entry_snapshots {' not in emission or \
            'for (head, actions) in heads {' not in emission:
        errors.append('check_aliasing.rs: the emission of the loops\' actions is not one block (rule 307)')
    if len(emission) < 4000 or bad_in(emission, ('self.fp.enabled',)):
        errors.append('check_aliasing.rs: the emission of the loops\' actions reads a footprint\'s phase, '
                      'depth, stub or proof (rule 307)')
    ca_fn_bodies = {}
    for nn, ss, bb, pp in functions(ca):
        ca_fn_bodies.setdefault(nn, []).append(bb)
    escape_capture = ('if self.pass.footprints_ungated { let meta = place.ty(&self.locals).is_ok_and(|leaf| '
                      'self.is_dyn_wide(leaf)); registers.push(Action::FpEscape { place: place.clone(), guard: '
                      'guard.clone(), frame: false, meta, }); }')
    for meth in sorted(set(re.findall(r'self\.([a-z_]\w*)\(', code(emission)))):
        for bb in ca_fn_bodies.get(meth, []):
            if bad_in(bb, ('self.fp.enabled', escape_capture)):
                errors.append(f'check_aliasing.rs: {meth}, which the emission of the loops\' actions calls, '
                              'reads a footprint\'s phase, depth, stub or proof (rule 307)')
    if code(ca).count(escape_capture) != 1:
        errors.append('check_aliasing.rs: the escape bit\'s store at an invariant\'s capture is not the one '
                      'footprint condition of the loops\' emission (rule 307)')
    m = re.search(r'fn insert_fp_loop\(', ca)
    if not m or bad.search(code(block_at(ca, m.end()))):
        errors.append('check_aliasing.rs: insert_fp_loop reads a footprint\'s phase, depth, stub or '
                      'proof (rule 307)')
    # The depth: the post mode's touch, and `fp_in_proof`, whose one caller among the loop
    # functions is the plain head's exposure line (in a proof every exposure into the tracked
    # allocation fails as undecided, so no passing iteration exposes: the head keeps the fields).
    fip = [b for f, s, b, a in by_name.get('fp_in_proof', [])]
    if fip != ['{ if fp_idle() { return false; } wfp!().depth != 0 }']:
        errors.append('aliasing_footprint.rs: fp_in_proof is not the depth test alone (rule 307)')
    fip_line = 'let v_unknown_exposed = (super::any_raw::<u8>() & 1 == 1) & !fp_in_proof();'
    for n in sorted(closure):
        for f, s, b, a in by_name.get(n, []):
            if re.search(r'\.depth\b', b) and n not in ('fp_after_call_touch', 'fp_in_proof'):
                errors.append(f'{f}: the loop function {n} reads the depth (rule 307)')
            uses = len(re.findall(r'(?<![\w:.])fp_in_proof\(', b))
            if uses and not (n == 'watched_aliasing_loop_head' and uses == 1 and fip_line in b):
                errors.append(f'{f}: the loop function {n} reads fp_in_proof (rule 307)')
            if re.search(r'\b(?:ungated|stubbed|begun|proof|phase)\b', b) and n != 'watched_fp_loop_begin':
                errors.append(f'{f}: the loop function {n} reads a footprint condition (rule 307)')
    lb = [b for f, s, b, a in by_name.get('watched_fp_loop_begin', [])]
    if len(lb) != 1 or len(re.findall(r'\bf\.(?:ungated|stubbed|depth)\b', lb[0])) != 2 or \
            'if f.ungated & f.stubbed { super::unsupported(MSG_FP_LOOP_UNGATED); }' not in lb[0]:
        errors.append('aliasing_footprint.rs: watched_fp_loop_begin\'s rule is not the fail-closed '
                      'after a stub alone (rule 307)')
    if len(re.findall(r'MSG_FP_LOOP_UNGATED', code(glue['aliasing_footprint.rs']))) != 2:
        errors.append('aliasing_footprint.rs: MSG_FP_LOOP_UNGATED is used elsewhere (rule 307)')

    # 308. The clauses' purity, which the loop lift relies on.
    run = re.search(r'fn run\(mut self, body: &mut MutableBody, is_harness: bool\) \{', ca)
    run_body = code(block_at(ca, run.end() - 1)) if run else ''
    if not re.match(r'\{ let span = body\.blocks\(\)\[0\]\.terminator\.source_info\.span; let loop_effects = loop_contract_effects\(self\.tcx, body\); '
                    r'let loop_panic_cut = self\.pass\.panic_not_failure\.filter\(\|_\| loop_contract_present\(self\.tcx, body\)\);', run_body):
        errors.append('check_aliasing.rs: the instrumentation does not run loop_contract_effects and, '
                      'where a panic is no failure, loop_contract_present first and unconditionally on every '
                      'body (rule 308)')
    if run_body.count('loop_effects') != 2 or 'if loop_effects { let msg = MSG_LOOP_CONTRACT_EFFECT.to_string(); ' \
            'self.insert(body, Action::Unsupported { msg }, &mut source, InsertPosition::Before); }' not in run_body:
        errors.append('check_aliasing.rs: a body with a loop whose clauses have an effect does not fail '
                      'closed at its entry (rule 308)')
    if run_body.count('loop_panic_cut') != 2 or 'if let Some(reason) = loop_panic_cut { let msg = ' \
            'reason.loop_contract_message().to_string(); self.insert(body, Action::Unsupported { msg }, ' \
            '&mut source, InsertPosition::Before); }' not in run_body:
        errors.append('check_aliasing.rs: a body with a loop contract does not fail closed at its entry '
                      'in a unit where a panic may end an execution without a failure (rule 308)')
    if not re.search(r'instrumenter\.run\(&mut body, is_harness\(instance, tcx\) \|\| is_automatic_harness\(instance\)\);', code(ca)):
        errors.append('check_aliasing.rs: the instrumented bodies do not go through run (rule 308)')
    ccs = read('library/kani_core/verus/check_count_sites.py')
    for pin in ("# 17. Loop contracts whose clauses have an effect, and loop contracts under should_panic.",
                "'loop_contract_effects': '",
                "lcp = one(ca_fns, 'loop_contract_present', errors, 'check_aliasing.rs')",
                "iap = one(ca_fns, 'is_alias_predicate', errors, 'check_aliasing.rs')"):
        if pin not in ccs:
            errors.append(f'check_count_sites.py: the pin `{pin[:40]}...` of the clauses\' purity is gone '
                          '(rule 308)')

    # 309. The head's choices: the glue calls the Verus-checked head functions with free
    # choices (`any_raw`) and assumes only their `ok`, at one site each, and the carried head's
    # begin has one footprint rule.
    fpb = {n: b for n, lst in by_name.items() for f, s, b, a in lst if f == 'aliasing_footprint.rs'}
    wtb = {n: b for n, lst in by_name.items() for f, s, b, a in lst if f == 'aliasing_watched.rs'}
    fpc = code(glue['aliasing_footprint.rs'])
    if fpb.get('watched_fp_loop_begin', '').strip() != (
            '{ if wfp_calls!(spec) != 0 { return; } let f = wfp!(); if f.ungated & f.stubbed { '
            'super::unsupported(MSG_FP_LOOP_UNGATED); } let e = unsafe { &(*snapshot).m }; let (fill, anc, ok) '
            '= watched_m::watched_fp_loop_w( e, super::any_raw::<u8>() & 1 == 1, super::any_raw(), ); '
            'super::assume(ok); f.lc_fill = fill; f.lc_anc = anc; f.loop_havocked = true; }'):
        errors.append('aliasing_footprint.rs: watched_fp_loop_begin is not the fail-closed after a stub, '
                      'then the free choice of W and the assumption of its ok (rule 309)')
    if not fpb.get('watched_fp_loop_tag', '').strip().endswith(
            'let (tag, ok) = watched_m::watched_fp_loop_tag(e, f.lc_fill, f.lc_anc, super::any_raw()); '
            'super::assume(ok); tag }'):
        errors.append('aliasing_footprint.rs: the carried tag is not a free choice whose ok is assumed '
                      '(rule 309)')
    if fpb.get('watched_fp_loop_fill', '').strip() != (
            '{ if wfp_calls!(spec) != 0 { return; } let f = wfp!(); if f.lc_fill { let ok = '
            'watched_m::watched_fp_loop_fill( wfp_m!(), f.lc_anc, super::any_raw(), super::any_raw(), '
            'super::any_raw(), super::any_raw(), super::any_raw(), ); super::assume(ok); } }'):
        errors.append('aliasing_footprint.rs: W\'s node is not filled from free choices whose ok is assumed '
                      '(rule 309)')
    head_args = ('common as u8, writers as u8, actives as u8, inits as u8, v_valid, v_active, v_frozen, '
                 'v_conflicted, v_initialized, v_unknown_exposed,')
    head_choices = (
        'let (v_valid, v_active, v_frozen, v_conflicted, v_initialized): (u8, u8, u8, u8, u8) = ( '
        'super::any_raw(), super::any_raw(), super::any_raw(), super::any_raw(), super::any_raw(), ); '
        'let v_unknown_exposed = (super::any_raw::<u8>() & 1 == 1) & !fp_in_proof(); let ok = wselect!( '
        f'watched_v1::watched_loop_head( wv1!(), &e.v1, {head_args} ), '
        f'watched_k::watched_loop_head( wk!(), &e.k, {head_args} ), '
        f'watched_m::watched_loop_head( wm!(), &e.m, {head_args} ) ); super::assume(ok);')
    if head_choices not in wtb.get('watched_aliasing_loop_head', ''):
        errors.append('aliasing_watched.rs: the plain head does not pass free choices to the monitors\' '
                      'heads and assume their ok (rule 309)')
    for f, t in glue.items():
        c = code(t)
        n_head = len(re.findall(r'watched_(?:v1|k|m)::watched_loop_head\(', c))
        n_fp = {k: len(re.findall(r'watched_m::watched_fp_loop_' + k + r'\(', c)) for k in ('w', 'tag', 'fill')}
        want_head = 3 if f == 'aliasing_watched.rs' else 0
        want_fp = 1 if f == 'aliasing_footprint.rs' else 0
        if n_head != want_head or any(v != want_fp for v in n_fp.values()):
            errors.append(f'{f}: the head functions are called at other sites (rule 309)')

    # 310. When the head assumes the invariant's clauses: where the loop starts, the clauses held
    # only if neither failed nor was undecided; the head assumes them only where they held there
    # or an iteration ended; its assumption of the invariant follows; every latch reports, and the
    # first one the entry's failures too.
    for n, want in [
        ('watched_fp_inv_begin', '{ let f = wfp!(); if f.alias_busy { super::unsupported(MSG_ALIAS_NESTED); } '
         'f.alias_busy = true; f.alias_ctx = ALIAS_CTX_CHECK; f.alias_fail = false; f.alias_undecided = false; }'),
        ('watched_fp_inv_entry', '{ let f = wfp!(); f.alias_busy = false; f.alias_ctx = ALIAS_CTX_IGNORE; let ok = '
         'holds & !f.alias_fail & !f.alias_undecided; (ok as u8) * INV_ENTRY_OK | (f.alias_fail as u8) * '
         'INV_ENTRY_FAIL | (f.alias_undecided as u8) * INV_ENTRY_UNDECIDED }'),
        ('watched_fp_inv_head', '{ let f = wfp!(); if f.alias_busy { super::unsupported(MSG_ALIAS_NESTED); } '
         'f.alias_busy = true; let assume = state & (INV_ENTRY_OK | INV_ITERATED) != 0; f.alias_ctx = if '
         'assume { ALIAS_CTX_ASSUME } else { ALIAS_CTX_IGNORE }; assume }'),
        ('watched_fp_inv_assume', '{ let f = wfp!(); f.alias_busy = false; f.alias_ctx = ALIAS_CTX_OUTSIDE; '
         'super::assume(!assume | holds); }'),
        ('watched_fp_inv_latch', '{ let f = wfp!(); f.alias_busy = false; f.alias_ctx = ALIAS_CTX_IGNORE; let s = '
         'unsafe { *state }; let here = (f.alias_fail as u8) * INV_CODE_STEP | (f.alias_undecided as u8) * '
         'INV_CODE_UNDECIDED; if s & INV_ITERATED == 0 { unsafe { *state = s | INV_ITERATED }; here | ((s & '
         'INV_ENTRY_FAIL != 0) as u8) * INV_CODE_ENTRY | ((s & INV_ENTRY_UNDECIDED != 0) as u8) * '
         'INV_CODE_UNDECIDED } else { here } }'),
    ]:
        if fpb.get(n, '').strip() != want:
            errors.append(f'aliasing_footprint.rs: {n} is not as the head\'s assumption of the clauses needs '
                          '(rule 310)')
    inv_consts = {m.group(1): int(m.group(2)) for m in re.finditer(r'const (INV_\w+): u8 = (\d+);', fpc)}
    if [inv_consts.get(k) for k in ('INV_ENTRY_OK', 'INV_ITERATED', 'INV_ENTRY_FAIL', 'INV_ENTRY_UNDECIDED')] != [1, 2, 4, 8] \
            or [inv_consts.get(k) for k in ('INV_CODE_ENTRY', 'INV_CODE_STEP', 'INV_CODE_UNDECIDED')] != [1, 2, 4]:
        errors.append('aliasing_footprint.rs: the invariant\'s states and codes are not distinct bits (rule 310)')

    c_ca = code(ca)
    # 309, continued. The head's choices, part 2: the loop functions assume only each Verus-checked
    # head function's `ok` and the loop clauses, each clause only where it runs at the head (`check`
    # false), never where the latch checks it; any other assumption fails (m6).
    assumes = sorted((n, m.group(1).strip()) for n in closure for f, s, b, a in by_name.get(n, [])
                     for m in re.finditer(r'super::assume\(([^;]*?)\);', b))
    if assumes != sorted([
            ('aliasing_loop_head', 'ok'),  # the tag table's head, which footprints never run (305)
            ('watched_aliasing_loop_head', 'ok'),
            ('watched_fp_loop_begin', 'ok'), ('watched_fp_loop_tag', 'ok'), ('watched_fp_loop_fill', 'ok'),
            ('watched_aliasing_loop_usable', 'code == WATCHED_RESULT_OK'),
            ('watched_fp_loop_clause', 'known & usable'),
            ('watched_fp_loop_consistent', 'ok'), ('watched_fp_loop_consistent_tag', 'ok'),
            ('watched_fp_loop_rel_clause', 'ok'),
            ('watched_fp_inv_assume', '!assume | holds')]):
        errors.append(f'the loop functions assume {assumes}, not only the head functions\' ok and the '
                      'loop clauses (rule 309)')
    for n, tail in [
        ('watched_fp_loop_clause', 'if check { if !known { 1 } else if !usable { 2 } else { 0 } } else { '
         'super::assume(known & usable); 0 } }'),
        ('watched_fp_loop_consistent', 'if !check { super::assume(ok); } ok }'),
        ('watched_fp_loop_consistent_tag', 'if !check { super::assume(ok); } ok }'),
        ('watched_fp_loop_rel_clause', 'if !check { super::assume(ok); } ok }'),
        ('watched_aliasing_loop_usable', 'if check { let opts = wopts!(); let poisoned = unsafe { *(&raw const '
         'WATCHED_POISON) }; if opts & WATCHED_OPT_PRUNE != 0 { let poison = opts & WATCHED_OPT_POISON != 0; let '
         'masked = poisoned & (poison || watched_is_ub(code)); let out = if masked { WATCHED_RESULT_OK } else { code '
         '}; let reported = (out == 1) | (out == 3) | (is_write & (out == 2)); unsafe { *(&raw mut WATCHED_POISON) = '
         'poisoned | reported }; out } else if (opts & WATCHED_OPT_POISON != 0) & poisoned { WATCHED_RESULT_OK } '
         'else { code } } else { super::assume(code == WATCHED_RESULT_OK); WATCHED_RESULT_OK } }'),
    ]:
        bodies = [b for f, s, b, a in by_name.get(n, [])]
        if len(bodies) != 1 or not bodies[0].strip().endswith(tail):
            errors.append(f'{n} assumes its clause other than at the head, or checks it other than at the '
                          'latch (rule 309)')
    # The premise of the plain head's exposure line (`!fp_in_proof()`, rule 307): inside a proof every
    # exposure into the tracked allocation fails as undecided. Every raw pointer the program exposes
    # reaches the exposure's model, which records it in the footprint state before the monitor's
    # (`check_total_sites.py`, rule 4), and that fails closed at a depth other than 0.
    if fpb.get('fp_expose_check', '').strip() != (
            '{ if !tracked { return; } if !wfp!().stubbed { wfp!().exposed_before_stub = true; } if '
            'wfp!().depth != 0 { super::unsupported( "Kani\'s aliasing checks cannot check this exposure in '
            'the proof of a \\ footprint: footprints do not describe which pointers a function exposes", ); } }'):
        errors.append('aliasing_footprint.rs: an exposure into the tracked allocation in a proof does not fail '
                      'as undecided (rule 309)')
    if not re.search(r'if matches!\(cast_kind, CastKind::PointerExposeAddress\) && '
                     r'operand\.ty\(body\.locals\(\)\)\.unwrap\(\)\.kind\(\)\.is_raw_ptr\(\) \{ let ptr = match operand '
                     r'\{ Operand::Move\(place\) => Operand::Copy\(place\.clone\(\)\), _ => operand\.clone\(\), \}; '
                     r'actions\.push\(Action::Expose \{ tag: self\.operand_tag\(operand\), ptr \}\); \}', c_ca) or \
            '(KaniModel::AliasingExpose, KaniModel::WatchedExpose),' not in c_ca or \
            c_ca.count('Action::Expose {') != 2:
        errors.append('check_aliasing.rs: a raw pointer the program exposes does not reach the exposure\'s model '
                      '(rule 309)')
    if [n for n, lst in by_name.items() for f, s, b, a in lst if 'fn_marker = "WatchedExposeModel"' in a] != \
            ['watched_aliasing_expose']:
        errors.append('aliasing_watched.rs: the exposure\'s model is not watched_aliasing_expose (rule 309)')

    # 333. The head's order, where it changes the states the head produces: the forget; the carried head
    # (`watched_fp_loop_begin`, then each carried tag); the roots' masks; `LoopHead` (which resets the
    # slots to those filled at the entry); the fill, then the carried clauses and the relations clause;
    # `FpLoopConsistent`; `SetTags`; `LoopUsable`; the invariant's registers and `FpInvariantAssume`.
    # Each assumed clause comes after the last action that makes what it reads, and nothing but the
    # carried head's begin writes `lc_fill` and `lc_anc`, nothing but the loop's entry the snapshot.
    head_list = ('let mut actions = forget; if let Some(carried) = &carried { actions.push(Action::FpLoop { at: '
                 'FpLoopAt::Head, snapshot, carried: carried.clone(), }); } self.pass.alarm_loop_head.set(true); '
                 'match entry_masks { Some(masks) => '
                 'actions.push(Action::FpLoopSetMasks { common: masks }), None => actions.push(roots), } '
                 'actions.push(Action::LoopHead { snapshot, common, outer: outer_loops.get(&head).copied(), }); if '
                 'let Some(carried) = carried { actions.push(Action::FpLoop { at: FpLoopAt::HeadAfter, snapshot, '
                 'carried }); } actions.extend(head_consistent); actions.push(Action::SetTags { assignments: resets '
                 '}); actions.extend(usable.into_iter().map(|(tag_local, is_write)| Action::LoopUsable { snapshot, '
                 'tag_local, is_write, check: false, })); if let Some((closure, state, registers)) = '
                 'invariants.get(&snapshot) { actions.extend(registers.clone()); actions.push(Action::FpInvariantAssume '
                 '{ closure: *closure, state: *state }); } heads.push((head, actions));')
    if c_ca.count(head_list) != 1 or c_ca.count('heads.push(') != 1:
        errors.append('check_aliasing.rs: the head\'s actions are not in the order the head\'s proof needs (rule 333)')
    ifl = code(block_at(ca, ca.find('fn insert_fp_loop(')))
    order = [m.group(1) for m in re.finditer(r'KaniModel::(WatchedFpLoop\w+)', ifl)]
    if order != ['WatchedFpLoopBegin', 'WatchedFpLoopTag', 'WatchedFpLoopFill', 'WatchedFpLoopClause',
                 'WatchedFpLoopKey', 'WatchedFpLoopKeyTag', 'WatchedFpLoopRel', 'WatchedFpLoopRelClause'] or \
            'if at == FpLoopAt::Head { let begin = self.model(KaniModel::WatchedFpLoopBegin, vec![]); let ret = ' \
            'unit_place(body, span); body.insert_call(&begin, source, position, vec![snap()], ret); for ' \
            '(tag_local, place, _) in &lc.carried {' not in ifl or \
            'if at == FpLoopAt::HeadAfter { let fill = self.model(KaniModel::WatchedFpLoopFill, vec![]); let ret ' \
            '= unit_place(body, span); body.insert_call(&fill, source, position, vec![], ret); } let check = at ' \
            '!= FpLoopAt::HeadAfter;' not in ifl:
        errors.append('check_aliasing.rs: the carried head does not begin before its tags, or fill after '
                      'LoopHead before its clauses (rule 333)')
    w = sorted(n for n, lst in by_name.items() for f, s, b, a in lst if re.search(r'\blc_(?:fill|anc)\s*=(?!=)', b))
    if w != ['watched_fp_init', 'watched_fp_loop_begin']:
        errors.append(f'aliasing_footprint.rs: lc_fill and lc_anc are written by {w} (rule 333)')
    if c_ca.count('Rvalue::AddressOf(RawPtrKind::Mut, Place::from(snapshot))') != 1 or \
            'Action::LoopEntry { snapshot } => { let model = self.model(KaniModel::AliasingLoopEntry, vec![]); let ptr ' \
            '= body.insert_assignment( Rvalue::AddressOf(RawPtrKind::Mut, Place::from(snapshot)),' not in c_ca:
        errors.append('check_aliasing.rs: a loop\'s snapshot is written other than where the loop starts '
                      '(rule 333)')

    # 335. The loop clauses' premise (1): every pointer a loop clause reads is carried or written by no
    # statement of the loop's body (`lvars_ok`, `unwritten`). The loop's live tracked pointers split
    # by the written set (rule 331): written, carried; otherwise fixed. A fixed pointer's key is
    # the one taken where the loop starts, at every head and latch; `LoopUsable` takes only
    # pointers the loop does not reassign; the other writes of a local in a body are inline
    # assembly, which Kani's codegen makes a failing check that stops the path.
    lcb = code(block_at(ca, ca.find('fn loop_carried(')))
    if 'if written.contains(local) { let place = place?; let ptr_ty = place.ty(body.locals()).ok()?; let is_write = ' \
            'self.carried_may_write(blocks, body, *local, ptr_ty); carried.push((*tag_local, place, is_write)); } ' \
            'else { fixed.push((*tag_local, place)); }' not in lcb or lcb.count('fixed.push(') != 1 or \
            lcb.count('carried.push(') != 1:
        errors.append('check_aliasing.rs: a pointer the loop writes is among the fixed ones, or a fixed one '
                      'among the carried (rule 335)')
    if 'if at != FpLoopAt::Entry && index >= lc.carried.len() { keys.push(lc.entry_keys[index]); continue; }' \
            not in ifl:
        errors.append('check_aliasing.rs: a fixed pointer\'s key is taken other than where the loop starts '
                      '(rule 335)')
    lub = code(block_at(ca, ca.find('    fn loop_usable(')))
    if 'if !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref)) || ' \
            'self.written.contains(&place.local) || self.this.spec_locals.contains(&place.local) { return; } ' \
            'if let Some(TagValue::Local(tag)) = self.this.place_tag(self.body, place) {' not in lub:
        errors.append('check_aliasing.rs: LoopUsable takes a pointer the loop reassigns (rule 335)')
    st_rs = code(read('kani-compiler/src/codegen_cprover_gotoc/codegen/statement.rs'))
    if 'TerminatorKind::InlineAsm { .. } => self.codegen_unimplemented_stmt( "TerminatorKind::InlineAsm",' not in st_rs:
        errors.append('statement.rs: inline assembly, which writes locals outside the written set, does not stop '
                      'the path (rule 335)')

    # 336. The loop clauses' premise (2): a clause's constants come from where the loop starts, and no clause
    # reads `T` where `T` was free there (`lclause_wf`). The relations' mask is the start's filled
    # slots, with `W` only between two carried pointers; `FpLoopConsistent`'s filled slots and
    # holders are the start's, and its masks the ones the loop's entry records
    # (`FpLoopMasks`, at the entry only). The clause functions are the monitor's (premise (3):
    # Verus specifies them there), whole; the glue's models pass them the loop's state where it
    # started (`snapshot`) as `e`, and the current one only for the tag's tree and the key.
    fm_fns = {}
    for nn, ss, bb, pp in functions(read(os.path.join(SRC, 'aliasing_footprint_monitor.rs'))):
        fm_fns.setdefault(nn, []).append(code(bb).strip())
    for n, want in [
        ('fp_loop_rel', '{ let m = (e.chosen & 3) | (with_w as u8); (a >= WATCHED_FP_KEY_NONE) | (b >= '
         'WATCHED_FP_KEY_NONE) | (a & !b & m == 0) }'),
        ('fp_loop_consistent', '{ if (tag == WATCHED_UNKNOWN_TAG) | (tag == WATCHED_OTHER_TAG) { return true; } if '
         '!watched_fp_own_tag(s, tag) { return false; } let below = watched_below(tag); let filled = e.chosen & 3; let '
         'act = if exact { below & 3 } else if tag == WATCHED_ROOT_TAG { WATCHED_ALL_SLOTS } else { watched_holders(e, '
         'below & 3) }; ((common as u8) & !below & filled == 0) & (!is_write | (((writers as u8) & !below & filled == 0) '
         '& (act & !(actives as u8) & filled == 0))) }'),
        ('watched_fp_loop_key', '{ if in_tracked & watched_fp_own_tag(s, tag) { watched_below(tag) } else { '
         'WATCHED_FP_KEY_NONE } }'),
    ]:
        if fm_fns.get(n) != [want]:
            errors.append(f'aliasing_footprint_monitor.rs: {n} reads its constants other than from where the loop '
                          'starts (rule 336)')
    if not re.search(r'pub const WATCHED_FP_KEY_NONE: u8 = 0x40;',
                     code(read(os.path.join(SRC, 'aliasing_footprint_monitor.rs')))):
        errors.append('aliasing_footprint_monitor.rs: the key outside every relation is not 0x40, above every '
                      'slot mask (rule 336)')
    snap = 'let e = unsafe { &(*snapshot).m };'
    for n, want in [
        ('watched_fp_loop_rel', '{ ' + snap + ' watched_m::fp_loop_rel(e, a, b, with_w) }'),
        ('watched_fp_loop_rel_clause', '{ if wfp_calls!(spec) != 0 { return true; } ' + snap + ' let ok = !held | '
         'watched_m::fp_loop_rel(e, a, b, with_w); if !check { super::assume(ok); } ok }'),
        ('watched_fp_loop_consistent', '{ if wfp_calls!(spec) != 0 { return true; } let obj = '
         'super::mem::pointer_object(ptr as *const u8); let in_tracked = (obj != 0) & (obj == '
         'wfp_m!().tracked_object_id); ' + snap + ' let ok = !in_tracked | watched_m::fp_loop_consistent( wfp_m!(), '
         'e, common, writers, actives, tag, is_write, exact, ); if !check { super::assume(ok); } ok }'),
        ('watched_fp_loop_consistent_tag', '{ if wfp_calls!(spec) != 0 { return true; } ' + snap + ' let ok = '
         'watched_m::fp_loop_consistent( wfp_m!(), e, common, writers, actives, tag, is_write, exact, ); if !check { '
         'super::assume(ok); } ok }'),
        ('watched_fp_loop_key', '{ let s = wfp_m!(); let obj = super::mem::pointer_object(ptr as *const u8); let '
         'in_tracked = (obj != 0) & (obj == s.tracked_object_id); watched_m::watched_fp_loop_key(s, tag, in_tracked) }'),
        ('watched_fp_loop_key_tag', '{ watched_m::watched_fp_loop_key(wfp_m!(), tag, true) }'),
    ]:
        if fpb.get(n, '').strip() != want:
            errors.append(f'aliasing_footprint.rs: {n} passes the clause functions other states or keys than the '
                          'reviewed ones (rule 336)')
    for n in ('fp_loop_rel', 'fp_loop_consistent'):
        if n in fpb:
            errors.append(f'aliasing_footprint.rs: a second {n} outside the monitor (rule 336)')

    # 338. The loop clauses' premise (3) with the exposure slots: the loop clauses read only `W` and
    # `T` (the slots of the proof's model of a loop), at the head and at the latches alike, since
    # both evaluate the same functions. `watched_fp_usable` (the carried pointers' `usable`, and
    # `kani::alias::usable_rd` and `usable_wr`), `fp_loop_rel` and `fp_loop_consistent` mask with 3;
    # `watched_loop_usable` reads only `W` already.
    if fm_fns.get('watched_fp_usable') != ['{ let below = watched_below(tag) & s.chosen & 3; let wm: u8 = if is_write '
                                           '{ 0xFF } else { 0 }; let bad = (below & !s.valid) | (wm & below & s.valid & '
                                           's.frozen) | (wm & below & s.protected & s.conflicted); '
                                           '!watched_fp_own_tag(s, tag) | (bad == 0) }']:
        errors.append('aliasing_footprint_monitor.rs: watched_fp_usable reads slots other than W and T (rule 338)')
    for n, part in [('fp_loop_rel', 'let m = (e.chosen & 3) | (with_w as u8);'),
                    ('fp_loop_consistent', 'let filled = e.chosen & 3;'),
                    ('fp_loop_consistent', 'let act = if exact { below & 3 }'),
                    ('fp_loop_consistent', 'watched_holders(e, below & 3)')]:
        if not any(part in b for b in fm_fns.get(n, [])):
            errors.append(f'aliasing_footprint_monitor.rs: {n} reads slots other than W and T (rule 338)')
    if c_fp_usable_calls(by_name) != {'watched_fp_loop_clause': 1, 'fp_alias_value': 2}:
        errors.append('aliasing_footprint.rs: watched_fp_usable is called outside the loop clauses and the '
                      'predicates, which read only W and T (rule 338)')

    # 339. The predicates `on_path` and `above` read the slots through the monitor's functions
    # alone (which Verus compiles), each reading only `W` and `T`: `fp_alias_value` calls
    # `watched_fp_on_path(s, tag)` for `on_path` and `watched_fp_above(s, tag, tag_q)` for
    # `above`, once each, and reads no field of the monitor's state and no slot mask itself.
    for n, want in [
        ('watched_fp_on_path', '{ s.chosen & s.valid & !watched_below(tag) & 3 == 0 }'),
        ('watched_fp_above', '{ watched_below(a) & s.chosen & !watched_below(b) & 3 == 0 }'),
    ]:
        if fm_fns.get(n) != [want]:
            errors.append(f'aliasing_footprint_monitor.rs: {n} is not the reviewed slot test of W and T (rule 339)')
    fav = [b for f, s_, b, a in by_name.get('fp_alias_value', [])]
    fav = fav[0] if len(fav) == 1 else ''
    if fav.count('ALIAS_ON_PATH => watched_m::watched_fp_on_path(s, tag),') != 1 or \
            fav.count('in_q & watched_m::watched_fp_above(s, tag, tag_q)') != 1:
        errors.append('aliasing_footprint.rs: fp_alias_value does not decide on_path and above by the '
                      'monitor\'s functions (rule 339)')
    if re.search(r'\bs\.\w+|\bwfp_m!\(\)\.|watched_below\(|watched_holders\(|\.chosen\b|\.valid\b', fav):
        errors.append('aliasing_footprint.rs: fp_alias_value reads the slots itself (rule 339)')
    for n in ('watched_fp_on_path', 'watched_fp_above'):
        callers = [c for c, lst in by_name.items() for f, s_, b, a in lst if f'watched_m::{n}(' in b]
        if callers != ['fp_alias_value']:
            errors.append(f'aliasing_footprint.rs: {n} is called outside fp_alias_value: {callers} (rule 339)')
    if '.map(|(a, b)| (a, b, a < c && b < c))' not in lcb:
        errors.append('check_aliasing.rs: a relation counts W other than between two carried pointers (rule 336)')
    if c_ca.count('Action::FpLoopMasks {') != 2 or 'actions.push(Action::FpLoopMasks { common: *masks });' not in \
            c_ca[c_ca.find('for (pred, snapshot, carried) in entry_snapshots {'):] or \
            'Action::FpLoopMasks { common } => { let model = self.model(KaniModel::WatchedFpLoopMasks, vec![]); ' \
            'body.insert_call(&model, source, position, vec![], Place::from(common)); }' not in c_ca:
        errors.append('check_aliasing.rs: the masks FpLoopConsistent reads are recorded other than where the loop '
                      'starts (rule 336)')

    # 311. The predicates' contexts.
    fa = [b for f, s, b, a in by_name.get('fp_alias', [])]
    if len(fa) != 1 or not re.fullmatch(
            r'\{ let ctx = if wfp!\(\)\.alias_on \{ wfp!\(\)\.alias_ctx \} else \{ ALIAS_CTX_OUTSIDE \}; '
            r'if ctx == ALIAS_CTX_OUTSIDE \{ super::unsupported\(MSG_ALIAS_OUTSIDE\); \} '
            r'if ctx == ALIAS_CTX_IGNORE \{ return true; \} '
            r'let value = fp_alias_value\(kind, p, range, q\); '
            r'if ctx == ALIAS_CTX_CHECK \{ let f = wfp!\(\); f\.alias_fail \|= value == ALIAS_FALSE; '
            r'f\.alias_undecided \|= value == ALIAS_UNDECIDED; \} '
            r'else if ctx == ALIAS_CTX_ASSUME \{ if kind != ALIAS_KNOWN \{ super::assume\(value != ALIAS_FALSE\); \} \} '
            r'else \{ super::unsupported\(MSG_ALIAS_CONTEXT\); \} true \}', fa[0].strip()):
        errors.append('aliasing_footprint.rs: fp_alias does not fail outside an invariant, ignore the '
                      'contract\'s evaluations, check false and undecided clauses, assume only that '
                      'a clause is not false at the head, and fail closed in any other context (rule 311)')
    fpt = code(glue['aliasing_footprint.rs'])
    consts = {m.group(1): int(m.group(2)) for m in re.finditer(r'const (ALIAS_CTX_\w+): u8 = (\d+);', fpt)}
    if sorted(consts) != ['ALIAS_CTX_ASSUME', 'ALIAS_CTX_CHECK', 'ALIAS_CTX_IGNORE', 'ALIAS_CTX_OUTSIDE'] or \
            len(set(consts.values())) != 4:
        errors.append('aliasing_footprint.rs: the predicates\' contexts are not four distinct '
                      'constants (rule 311)')
    for m in re.finditer(r'alias_ctx(?:\s*:\s*|\s*=\s*)(?!=)([^;,]*)', fpt):
        rhs = m.group(1).strip()
        if not re.fullmatch(r'ALIAS_CTX_(?:OUTSIDE|IGNORE|CHECK)|if assume \{ ALIAS_CTX_ASSUME \} else \{ ALIAS_CTX_IGNORE \}', rhs):
            if not rhs.startswith('u8') and not rhs.startswith('if wfp!()'):
                errors.append(f'aliasing_footprint.rs: alias_ctx is set to `{rhs}` (rule 311)')
    for n in ('watched_fp_inv_begin', 'watched_fp_inv_head'):
        b = [b for f, s, b, a in by_name.get(n, [])]
        if len(b) != 1 or not re.search(r'let f = wfp!\(\); if f\.alias_busy \{ super::unsupported\(MSG_ALIAS_NESTED\); \} f\.alias_busy = true;', b[0]):
            errors.append(f'aliasing_footprint.rs: {n} does not fail a nested evaluation (rule 311)')

    # 312. The latch and the invariant's actions.
    c_ca = code(ca)
    for e, what in [
        (r'for \(pred, block\) in blocks\.iter\(\)\.enumerate\(\) \{ if pred != bb && in_loop\.contains\(&pred\) && !outside\.contains\(&pred\) && block\.terminator\.successors\(\)\.contains\(head\) \{ work\.push\(\( SourceInstruction::Terminator \{ bb: pred \}, vec!\[Action::Unsupported \{ msg: MSG_LOOP_BACK_EDGE\.to_string\(\) \}\], vec!\[\],? ?\)\); \} \}',
         'the fail-closed at every other back edge'),
        (r'before\.push\(Action::LoopLatch \{ snapshot, common \}\);', 'the latch\'s check'),
        (r'if let Some\(\(closure, state, _\)\) = inv_state\.and_then\(\|_\| invariants\.get\(&snapshot\)\) \{ before\.push\(Action::FpInvariantLatch \{ closure: \*closure, state: \*state \}\); \}',
         'the invariant\'s latch'),
        (r'actions\.push\(Action::FpInvariantAssume \{ closure: \*closure, state: \*state \}\);', 'the head\'s assumption'),
        (r'actions\.push\(Action::FpInvariantEntry \{ closure: \*closure, state: \*state \}\);', 'the entry\'s check'),
    ]:
        if not re.search(e, c_ca):
            errors.append(f'check_aliasing.rs: the loops\' lowering lacks {what} (rule 312)')
    if len(re.findall(r'Action::FpInvariantLatch \{', c_ca)) != 2:
        errors.append('check_aliasing.rs: FpInvariantLatch is emitted or lowered elsewhere (rule 312)')
    latch = match_arm(lowering, 'Action::FpInvariantLatch { closure, state } => {')
    if not latch or not all(x in code(latch) for x in ('INV_CODE_ENTRY', 'INV_CODE_STEP', 'INV_CODE_UNDECIDED')) and \
            not re.search(r'\(1, MSG_\w+\), \(2, MSG_\w+\), \(4, MSG_\w+\)', code(latch)):
        errors.append('check_aliasing.rs: the invariant\'s latch does not report the entry\'s, the '
                      'step\'s and the undecided failures (rule 312)')

    # The latch's order (every latch checks): every check where an iteration ends is an action before the latch's
    # register call, which jumps to the head (where the step case ends), and the invariant's registers
    # are written before `FpInvariantLatch` reads them.
    latch_list = ('before.clear(); after.clear(); before.push(Action::LoopLatch { snapshot, common }); let mut '
                  'inv_state = None; if self.fp.enabled && self.pass.watched && self.pass.loop_contracts && let '
                  'Some((closure, registers)) = self.invariant_captures(body, args) && invariant_uses_alias(self.tcx, '
                  'body, closure) { before.extend(registers.clone()); let state = '
                  'body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut); inv_state = Some(state); '
                  'invariants.insert(snapshot, (closure, state, registers)); } let usable = if self.pass.watched && '
                  'loop_usable_enabled() { self.loop_usable(body, &blocks, &in_loop, &written) } else { vec![] }; for '
                  '(tag_local, is_write) in &usable { before.push(Action::LoopUsable { snapshot, tag_local: '
                  '*tag_local, is_write: *is_write, check: true, }); } if let Some(carried) = &carried { '
                  'before.push(Action::FpLoop { at: FpLoopAt::Latch, snapshot, carried: carried.clone(), }); } if let '
                  'Some((closure, state, _)) = inv_state.and_then(|_| invariants.get(&snapshot)) { '
                  'before.push(Action::FpInvariantLatch { closure: *closure, state: *state }); }')
    em_code = code(emission)
    if c_ca.count(latch_list) != 1 or re.search(r'\bafter\.(?:push|extend|insert)\(', em_code[:em_code.find(
            'let forget = self.loop_forget(')] if 'let forget = self.loop_forget(' in em_code else em_code):
        errors.append('check_aliasing.rs: a check of the latch runs after its register call, or the invariant\'s '
                      'latch reads its registers before they are written (rule 312)')

    # 313. Where the predicates read their tags.
    tg = [b for f, s, b, a in by_name.get('fp_alias_tag', [])]
    if len(tg) != 1 or not re.search(r'let tag = aliasing_load_tag\(slot\);', tg[0]) or \
            not re.search(r'\(tag, \(obj != 0\) & \(obj == s\.tracked_object_id\) & in_range\)', tg[0]):
        errors.append('aliasing_footprint.rs: fp_alias_tag does not read the tag store at the captured '
                      'variable, or decides outside the tracked object (rule 313)')
    val = [b for f, s, b, a in by_name.get('fp_alias_value', [])]
    if len(val) != 1 or not re.search(
            r'let \(tag, in_tracked\) = fp_alias_tag\(p, range\); if !in_tracked \{ return ALIAS_OTHER; \} '
            r'let s = wfp_m!\(\); let own = watched_m::watched_fp_own_tag\(s, tag\); '
            r'if kind == ALIAS_KNOWN \{ return \(\(tag == watched_m::WATCHED_OTHER_TAG\) \| own\) as u8; \} '
            r'if !own \{ return ALIAS_UNDECIDED; \}', val[0]):
        errors.append('aliasing_footprint.rs: fp_alias_value decides a tag it does not own (rule 313)')
    if len(re.findall(r'fp_alias_tag\(', fpt)) != 3:
        errors.append('aliasing_footprint.rs: fp_alias_tag has other callers (rule 313)')
    if not re.search(r'pub trait AliasPointer: sealed::Sealed', fpt):
        errors.append('aliasing_footprint.rs: AliasPointer is not sealed (rule 313)')
    preds = {'AliasUsableRd', 'AliasUsableWr', 'AliasOnPath', 'AliasAbove', 'AliasKnown'}
    lib_preds = set()
    for n, lst in by_name.items():
        for f, s, b, a in lst:
            m = re.search(r'fn_marker = "(Alias\w+)Model"', a)
            if m and n.startswith('alias_'):
                lib_preds.add(m.group(1))
    if lib_preds != preds:
        errors.append(f'aliasing_footprint.rs: the kani::alias predicates are {sorted(lib_preds)}, not the '
                      'five the compiler exempts (rule 313)')
    m = re.search(r'fn is_alias_predicate\(locals: &\[rustc_public::mir::LocalDecl\], func: &Operand\) -> bool \{', ca)
    iap = code(block_at(ca, m.end() - 1)) if m else ''
    listed = set(re.findall(r'KaniModel::(\w+)', iap))
    if listed != preds or not re.fullmatch(
            r'\{ let Ok\(ty\) = func\.ty\(locals\) else \{ return false \}; let TyKind::RigidTy\(RigidTy::FnDef\(def, _\)\) = ty\.kind\(\) else \{ return false \}; '
            r'matches!\( KaniFunction::try_from\(def\), Ok\(KaniFunction::Model\( KaniModel::\w+(?: \| KaniModel::\w+){4} \)\) \) \}', iap.strip()):
        errors.append('check_aliasing.rs: is_alias_predicate exempts other calls than the five '
                      'predicates of kani::alias (rule 313)')

    # 330. What the predicates mean (`theorem_alias_head`, `lemma_clause_view`): each a statement
    # about every filled slot above the pointer, decided only for the allocation's own tree.
    fpb = {n: b for n, lst in by_name.items() for f, s, b, a in lst if f == 'aliasing_footprint.rs'}
    for n, want in [
        ('fp_alias_value', '{ let (tag, in_tracked) = fp_alias_tag(p, range); if !in_tracked { return ALIAS_OTHER; } '
         'let s = wfp_m!(); let own = watched_m::watched_fp_own_tag(s, tag); if kind == ALIAS_KNOWN { return '
         '((tag == watched_m::WATCHED_OTHER_TAG) | own) as u8; } if !own { return ALIAS_UNDECIDED; } let value = '
         'match kind { ALIAS_USABLE_RD => watched_m::watched_fp_usable(s, tag, false), ALIAS_USABLE_WR => '
         'watched_m::watched_fp_usable(s, tag, true), ALIAS_ON_PATH => watched_m::watched_fp_on_path(s, tag), _ => { '
         'let (tag_q, in_q) = fp_alias_tag(q, usize::MAX); if in_q & !watched_m::watched_fp_own_tag(s, tag_q) { '
         'return ALIAS_UNDECIDED; } in_q & watched_m::watched_fp_above(s, tag, tag_q) } }; value as u8 }'),
        ('fp_alias_tag', '{ let tag = aliasing_load_tag(slot); let ptr = unsafe { *(slot as *const *const u8) }; '
         'let obj = super::mem::pointer_object(ptr); let start = super::mem::pointer_offset(ptr); let s = wfp_m!(); '
         'let in_range = (range == usize::MAX) || ((s.tracked_offset >= start) && (s.tracked_offset - start < '
         'range)); (tag, (obj != 0) & (obj == s.tracked_object_id) & in_range) }'),
        ('fp_alias_range', '{ if !P::RANGED { return usize::MAX; } if !P::SLICE { return P::ELEM; } if P::ELEM == 0 '
         '{ return 0; } let len = unsafe { (*(p as *const P as *const [usize; 2]))[1] }; if len > usize::MAX / '
         'P::ELEM { usize::MAX } else { len * P::ELEM } }'),
        ('alias_usable_rd', '{ let p_ptr = p as *const P as *const u8; fp_alias(ALIAS_USABLE_RD, p_ptr, '
         'fp_alias_range(p), p_ptr) }'),
        ('alias_usable_wr', '{ let p_ptr = p as *const P as *const u8; fp_alias(ALIAS_USABLE_WR, p_ptr, '
         'fp_alias_range(p), p_ptr) }'),
        ('alias_on_path', '{ let p_ptr = p as *const P as *const u8; fp_alias(ALIAS_ON_PATH, p_ptr, '
         'fp_alias_range(p), p_ptr) }'),
        ('alias_above', '{ fp_alias(ALIAS_ABOVE, p as *const P as *const u8, fp_alias_range(p), q as *const Q as '
         '*const u8) }'),
        ('alias_known', '{ let p_ptr = p as *const P as *const u8; fp_alias(ALIAS_KNOWN, p_ptr, fp_alias_range(p), '
         'p_ptr) }'),
    ]:
        if fpb.get(n, '').strip() != want:
            errors.append(f'aliasing_footprint.rs: {n} is not the predicate the head\'s theorem describes (rule 330)')
    alias_consts = {m.group(1): int(m.group(2)) for m in re.finditer(r'const (ALIAS_(?!CTX_)\w+): u8 = (\d+);', fpc)}
    if alias_consts != {'ALIAS_USABLE_RD': 0, 'ALIAS_USABLE_WR': 1, 'ALIAS_ON_PATH': 2, 'ALIAS_ABOVE': 3,
                        'ALIAS_KNOWN': 4, 'ALIAS_FALSE': 0, 'ALIAS_OTHER': 2, 'ALIAS_UNDECIDED': 3}:
        errors.append(f'aliasing_footprint.rs: the predicates\' kinds and values are {alias_consts} (rule 330)')

    # 331. Every loop with a contract gets its head, and every pointer it assigns is written there:
    # the loop detection is the marker of the register function the loop macro defines, and the
    # written set takes assignments and call destinations (but writes through a pointer).
    if not re.search(r'fn is_loop_contract_register\(&self, body: &MutableBody, func: &Operand\) -> bool \{ '
                     r'if !self\.pass\.loop_contracts \{ return false; \} fn_def\(body, func\)\.is_some_and\(\|\(def, _\)\| \{ KaniAttributes::for_def_id\(self\.tcx, '
                     r'def\.def_id\(\)\)\.fn_marker\(\) == Some\(Symbol::intern\("kani_register_loop_contract"\)\) \}\) \}',
                     code(ca)):
        errors.append('check_aliasing.rs: the loop detection is not the register function\'s marker (rule 331)')
    lc_macro = code(read('library/kani_macros/src/sysroot/loop_contracts/mod.rs'))
    if lc_macro.count('quote!(#[kanitool::fn_marker = "kani_register_loop_contract"])') != 1 or \
            len(re.findall(r'fn_marker = "kani_register_loop_contract\w', lc_macro)):
        errors.append('loop_contracts/mod.rs: the register function does not carry the marker the loop '
                      'detection reads (rule 331)')
    if not re.search(r'let mut written: HashSet<Local> = in_loop \.iter\(\) \.flat_map\(\|b\| \{ let block = &blocks\[\*b\]; '
                     r'block \.statements \.iter\(\) \.filter_map\(\|stmt\| match &stmt\.kind \{ '
                     r'StatementKind::Assign\(place, _\) => Some\(place\), _ => None, \}\) \.chain\(match '
                     r'&block\.terminator\.kind \{ TerminatorKind::Call \{ destination, \.\. \} => Some\(destination\), '
                     r'_ => None, \}\) \.filter\(\|place\| \{ !place\.projection\.iter\(\)\.any\(\|e\| matches!\(e, '
                     r'ProjectionElem::Deref\)\) \}\) \.map\(\|place\| place\.local\) \}\) \.collect\(\); '
                     r'written\.extend\(self\.binding_targets\.iter\(\)\.copied\(\)\);', code(ca)):
        errors.append('check_aliasing.rs: the loop\'s written set misses assignments, call destinations or the '
                      'loop modifies targets (rule 331)')

    # 332. Kani's state outside the loop's havoc, for every function of the model: the glue and the monitors hold no closure, no
    # function nested in another, and no method (their impls have constants only), so every
    # function of the model is a free item of a module, which `is_aliasing_model` gives the prefix.
    for f in GLUE + MONITORS:
        t = read(os.path.join(SRC, f))
        fs = functions(t)
        spans = [(pos, pos + len(sig) + len(body)) for name, sig, body, pos in fs]
        for name, sig, body, pos in fs:
            if re.search(r'(?:[=(,{;]|=>|\breturn)\s*(?:move\s+)?\|', code(body)):
                errors.append(f'{f}: {name} holds a closure, which gets no goto prefix (rule 332)')
            if any(s0 < pos < e0 for s0, e0 in spans if (s0, e0) != (pos, pos + len(sig) + len(body))):
                errors.append(f'{f}: {name} is nested in another function (rule 332)')
        for m in re.finditer(r'\b(?:impl|trait)\b[^{;]*\{', code(t)):
            blk = block_at(code(t), m.end() - 1)
            if re.search(r'\bfn\s', blk):
                errors.append(f'{f}: an impl or trait has a method, which gets no goto prefix (rule 332)')

    # 343. The modifies wrapper's references to whole arguments, the loads through them, and the
    # latch's check of the roots.
    ca_bodies = {}
    for nn, ss, bb, pp in functions(ca):
        ca_bodies.setdefault(nn, []).append(code(bb))
    def ca_one(name):
        bodies = ca_bodies.get(name, [])
        if len(bodies) != 1:
            errors.append(f'check_aliasing.rs: {len(bodies)} functions named {name} (rule 343)')
            return ''
        return bodies[0]
    wac = ca_one('whole_argument_captures')
    if ('.filter(|(_, capture)| { capture.place.projections.is_empty() && matches!(capture.place.base, '
            'PlaceBase::Upvar(_)) && params.contains(&capture.get_root_variable()) }) .filter_map(|(field, '
            'capture)| match capture.info.capture_kind { UpvarCapture::ByRef(BorrowKind::Immutable) => '
            'Some((field, false)), UpvarCapture::ByRef(BorrowKind::UniqueImmutable) => Some((field, true)), '
            '_ => None, }) .collect() }') not in wac or wac.count('UpvarCapture::') != 2 \
            or 'BorrowKind::Mutable' in wac:
        errors.append('check_aliasing.rs: whole_argument_captures accepts other captures than the immutable '
                      'and unique immutable borrows of whole parameters (rule 343)')
    acp = ca_one('arg_capture_places')
    if not re.search(r'if env_written\(body\) \{ return ArgCaptures::default\(\); \} '
                     r'let copies = local_copies\(body, \|place\| is_capture\(place\)\.then\(\|\| place\.clone\(\)\)\); '
                     r'let copies: HashMap<Local, Place> = copies\.into_iter\(\)\.filter_map\(\|\(local, copy\)\| '
                     r'Some\(\(local, copy\?\)\)\)\.collect\(\); let written = capture_writes\(body, &fields, &copies\); '
                     r'let kept = \|place: &Place\| \{ matches!\( place\.projection\.as_slice\(\), '
                     r'\[ProjectionElem::Field\(field, _\)\] if !written\.contains\(field\) \) \}; '
                     r'let copies: HashMap<Local, Place> = copies\.into_iter\(\)\.filter\(\|\(_, place\)\| kept\(place\)\)\.collect\(\); '
                     r'let fields: HashSet<usize> = fields\.into_keys\(\)\.filter\(\|field\| !written\.contains\(field\)\)\.collect\(\); '
                     r'let mut captures = ArgCaptures \{ fields, copies, loads: HashMap::new\(\) \}; '
                     r'let no_mutated = HashSet::new\(\); captures\.loads = local_copies\(body, \|place\| '
                     r'through_arg_capture\(place, &captures, &no_mutated\)\)', acp) \
            or acp.count('ArgCaptures {') != 1:
        errors.append('check_aliasing.rs: arg_capture_places keeps a field through which the wrapper may write '
                      'the argument, or computes the loads before dropping it (rule 343)')
    if not re.search(r'arg_captures: arg_capture_places\(body, whole_argument_captures\(tcx, instance\)\),', code(ca)) \
            or len(re.findall(r'\barg_capture_places\(', ca)) != 2:
        errors.append('check_aliasing.rs: the instrumenter\'s captures do not come from arg_capture_places '
                      'alone (rule 343)')
    cw = ca_one('capture_writes')
    for pin, what in [
        ('fn visit_place(&mut self, place: &Place, ptx: PlaceContext, _: Location) { if ptx.is_mutating() && '
         'let Some(field) = self.field(place, &[CapturePlace::Argument]) { self.written.insert(field); } }',
         'a mutating use of the argument'),
        ('Operand::Copy(place) | Operand::Move(place) => { if matches!(operand, Operand::Move(_)) && let '
         'Some(field) = self.field(place, &[CapturePlace::Argument]) { self.written.insert(field); } if let '
         'Some(field) = self.field(place, &[CapturePlace::Reference]) && self.unique(field) && '
         '!self.copy_stmt { self.written.insert(field); } }', 'a move of the argument, or a use of a unique reference'),
        ('Rvalue::AddressOf(kind, place) => { let unread = *kind == RawPtrKind::Const && '
         'self.dest.is_some_and(|dest| self.mentions.get(&dest) == Some(&1)); if let Some(field) = '
         'self.field(place, &[CapturePlace::Argument, CapturePlace::Reference]) && self.unique(field) && '
         '!unread { self.written.insert(field); } }', 'a raw borrow through a unique reference'),
        ('Rvalue::CopyForDeref(place) => { if let Some(field) = self.field(place, &[CapturePlace::Reference]) && '
         'self.unique(field) && !self.copy_stmt { self.written.insert(field); } }', 'a deref copy of a unique reference'),
        ('(self.copy_stmt, self.dest) = match &stmt.kind { StatementKind::Assign(lhs, rvalue) if '
         'lhs.projection.is_empty() => ( matches!( rvalue, Rvalue::CopyForDeref(place) | '
         'Rvalue::Use(Operand::Copy(place), _) if self.copies.get(&lhs.local) == Some(place) ), Some(lhs.local), '
         '), _ => (false, None), }; self.super_statement(stmt, location); (self.copy_stmt, self.dest) = (false, None); }',
         'the copies\' assignments'),
        ('fn visit_terminator(&mut self, term: &Terminator, location: Location) { (self.copy_stmt, self.dest) = '
         '(false, None); self.super_terminator(term, location); }', 'the terminators'),
        ('fn unique(&self, field: usize) -> bool { self.fields.get(&field) == Some(&true) }', 'the unique references'),
        ('if !matches!(stmt.kind, StatementKind::StorageLive(_) | StatementKind::StorageDead(_)) { '
         'self.super_statement(stmt, location); }', 'the mentions of a raw pointer'),
        ('for block in body.blocks() { mentions.visit_basic_block(block); }', 'the mentions of every block'),
        ('for block in body.blocks() { scan.visit_basic_block(block); } scan.written }', 'every block'),
    ]:
        if pin not in cw:
            errors.append(f'check_aliasing.rs: capture_writes misses {what} (rule 343)')
    if cw.count('self.written.insert(field)') != 5 or 'self.written.remove' in cw:
        errors.append('check_aliasing.rs: capture_writes records other writes than the pinned ones (rule 343)')
    if ('let kind = match rest { [ProjectionElem::Deref, below @ ..] => { if below.iter().any(|e| '
            'matches!(e, ProjectionElem::Deref)) { CapturePlace::Below } else { CapturePlace::Argument } } _ => '
            'CapturePlace::Reference, };') not in ca_one('capture_place'):
        errors.append('check_aliasing.rs: capture_place takes for the argument a place below another '
                      'dereference, or the reference for the argument (rule 343)')
    if ca_one('capture_load') != (
            '{ let ptr = root_ptrs.get(&tag_local).filter(|ptr| ptr.projection.is_empty())?; let loaded = '
            'captures.loads.get(&ptr.local)?; let TagValue::Load(place) = value else { return None }; if '
            'through_arg_capture(place, captures, &HashSet::new()).as_ref() != Some(loaded) { return None; } '
            'let mut pointee = loaded.clone(); pointee.projection.push(ProjectionElem::Deref); Some(pointee) }'):
        errors.append('check_aliasing.rs: capture_load takes another copy for an exact use (rule 343)')
    if '.or_else(|| capture_load(*tag_local, value, root_ptrs, arg_captures)); defs.entry(*tag_local)' \
            '.or_default().push(Def::Tag(value.clone(), place)); }' not in code(ca) \
            or len(re.findall(r'\bcapture_load\(', ca)) != 2 or len(re.findall(r'\w*captures\.loads\b', ca)) != 2:
        errors.append('check_aliasing.rs: the roots take a copy for an exact use elsewhere than from '
                      'capture_load (rule 343)')
    latch = match_arm(ca, 'Action::LoopLatch { snapshot, common } => {')
    if not latch or code(latch) != (
            '{ let model = self.model(KaniModel::AliasingLoopLatch, vec![]); let ptr = body.insert_assignment( '
            'Rvalue::AddressOf(RawPtrKind::Const, Place::from(snapshot)), source, position, ); let ok = '
            'body.new_local(Ty::bool_ty(), span, Mutability::Mut); let u64_ty = Ty::unsigned_ty(UintTy::U64); '
            'let field = |index| Place { local: common, projection: vec![ProjectionElem::Field(index, u64_ty)], }; '
            'body.insert_call( &model, source, position, vec![ Operand::Move(Place::from(ptr)), '
            'Operand::Copy(field(0)), Operand::Copy(field(1)), Operand::Copy(field(2)), Operand::Copy(field(3)), '
            '], Place::from(ok), ); let check_type = if self.pass.watched && cost_opt("poison") { '
            '&self.pass.check_type } else { &self.pass.unknown_check_type }; body.insert_check(check_type, '
            'source, position, Some(ok), MSG_LOOP_ROOTS); }'):
        errors.append('check_aliasing.rs: the latch does not check the masks the head used (rule 343)')
    head = match_arm(ca, 'Action::LoopHead { snapshot, common, outer } => {')
    if not head or not code(head).endswith('body.insert_call( &model, source, position, '
                                           'vec![Operand::Move(Place::from(ptr)), outer_inits], Place::from(common), ); }') \
            or 'self.model(KaniModel::AliasingLoopHead, vec![])' not in code(head):
        errors.append('check_aliasing.rs: the head does not assign the masks the latch checks (rule 343)')
    if '(KaniModel::AliasingLoopLatch, KaniModel::WatchedLoopLatch),' not in code(ca) \
            or 'actions.push(Action::LoopHead { snapshot, common, outer: outer_loops.get(&head).copied(), });' \
            not in code(ca):
        errors.append('check_aliasing.rs: the latch\'s model or the head\'s masks are another loop\'s (rule 343)')
    wl = [b for f, s, b, a in by_name.get('watched_aliasing_loop_latch', []) if f == 'aliasing_watched.rs']
    if len(wl) != 1 or not re.search(r'watched_m::watched_loop_latch\( wm!\(\), &e\.m, common as u8, writers as u8, '
                                     r'actives as u8, inits as u8, \)', wl[0]):
        errors.append('aliasing_watched.rs: the latch does not pass the head\'s masks to the monitor (rule 343)')
    lmasks = 'common as u8, writers as u8, actives as u8, inits as u8, )'
    if wl != ['{ if wcalls!(spec) != 0 { return true; } let e = unsafe { &*snapshot }; let ok = wselect!( '
              'watched_v1::watched_loop_latch( wv1!(), &e.v1, ' + lmasks + ' & (e.v1_lost | !unsafe { *(&raw const '
              'WATCHED_V1_LOST) }), watched_k::watched_loop_latch( wk!(), &e.k, ' + lmasks + ', '
              'watched_m::watched_loop_latch( wm!(), &e.m, ' + lmasks + ' ); if wopts!() & WATCHED_OPT_POISON != 0 { '
              'let poisoned = unsafe { *(&raw const WATCHED_POISON) }; unsafe { *(&raw mut WATCHED_POISON) = '
              'poisoned | !ok }; ok | poisoned } else { ok } }']:
        errors.append('aliasing_watched.rs: watched_aliasing_loop_latch is not the reviewed body, which passes '
                      'the head\'s masks unchanged to each monitor\'s latch (rule 343)')

    # 334. The model's calls that DFCC instruments, which it makes without DFCC's write-set
    # parameter (a missing argument CBMC fills with a nondeterministic value): rule 304's
    # allow-list. Their results and everything the gate reads of them depend only on their own
    # arguments: the hooks' bodies that codegen generates (`__kani_global_object`,
    # `__kani_inert_object`, `__kani_idata_points_into`) are comparisons of object ids and
    # returns, with no write, call or assumption, so DFCC adds nothing to them that reads the write
    # set; the core functions of the allow-list (`size_of`, `ptr::null`, the raw pointers'
    # `wrapping_add`) write no memory and assume nothing either.
    hooks_rs = read('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs')
    for gen in ('codegen_global_object_fn', 'codegen_inert_object_fn', 'codegen_idata_points_into_fn',
                'codegen_read_only_object_fn'):
        bodies = [b for n, s, b, p in functions(hooks_rs) if n == gen]
        kinds = set(re.findall(r'\bStmt::(\w+)', code(bodies[0]))) if len(bodies) == 1 else {'?'}
        if not kinds or not kinds <= {'block', 'if_then_else', 'ret'} or \
                re.search(r'\.call\(|BuiltinFn|assume|assert|assign', code(bodies[0]) if bodies else '?'):
            errors.append(f'hooks.rs: {gen} builds statements other than tests of object ids and returns '
                          '(rule 334)')

    # 341. The loop head keeps the Reserved slots with interior mutability that no write of the loop
    # may be local to, and the latch checks it, in the three watched monitors alike.
    rim = 'e.interior & !e.active & !e.frozen & !may_activate;'
    for mf, head, latch, pins in [
        ('aliasing_watched_monitor.rs', 'watched_slot_loop_head', 'watched_slot_loop_latch',
         ('let rim = ' + rim + ' let valid = keep & e.valid & (v_valid | writer | local | rim);',
          'let rim = ' + rim + ' let lost = (writer | rim) & e.valid & !x.valid;')),
        ('aliasing_watched_monitor_k.rs', 'watched_slot_loop_head', 'watched_slot_loop_latch',
         ('let rim = ' + rim + ' let valid = keep & e.valid & (v_valid | writer | local | rim);',
          'let rim = ' + rim + ' let lost = (writer | rim) & e.valid & !x.valid;')),
        ('aliasing_watched_monitor_m.rs', 'watched_loop_head', 'watched_loop_latch',
         ('let rim_kept = ' + rim + ' let valid = keep & e.valid & (v_valid | writers | common | rim_kept);',
          'let rim_kept = ' + rim + ' let lost = (writers | rim_kept) & e.valid & !s.valid;')),
    ]:
        fns, sigs = {}, {}
        for nn, ss, bb, pp in functions(read(os.path.join(SRC, mf))):
            fns.setdefault(nn, []).append(code(bb))
            sigs.setdefault(nn, []).append(code(ss))
        for n, pin in ((head, pins[0]), (latch, pins[1])):
            b = fns.get(n, [])
            if len(b) != 1 or pin not in b[0] or b[0].count('e.interior & !e.active & !e.frozen') != 1:
                errors.append(f'{mf}: {n} does not keep (or check) the interior-mutable Reserved slots no '
                              'write of the loop is local to, from the snapshot only (rule 341)')
                continue
            names, has_mut = params(sigs[n][0])
            again = rebound(b[0], names)
            if 'may_activate' not in names or has_mut or again:
                errors.append(f'{mf}: {n} binds its inputs again ({", ".join(again) or "mut"}), so the Reserved '
                              'slots it keeps or checks are not the ones the caller passed (rule 341)')
        m_latch = 'm' if mf.endswith('_m.rs') else 'slot'
        lb = fns.get(latch, [''])[0]
        act = ('let activated = !may_activate & e.valid & !e.frozen & !e.active & s.valid & (s.frozen | s.active);'
               if m_latch == 'm' else
               'let activated = !may_activate & e.valid & !e.frozen & !e.active & x.valid & (x.frozen | x.active);')
        tail = ('(e.chosen & ((common & !keep) | lost | activated | inited) == 0) & (e.lost | !s.lost) }'
                if m_latch == 'm' else '!e.chosen | ((!local | keep) & !lost & !activated & !inited) }')
        if not lb.endswith(' ' + tail) or lb.count(act) != 1 or len(re.findall(r'\blet (?:mut )?(?:lost|activated|'
                                                                             r'rim|rim_kept|keep)\b', lb)) != 4:
            errors.append(f'{mf}: {latch}\'s result is not the reviewed one, which fails an iteration for every '
                          'slot of `lost` and `activated` (rule 341)')

    # 342. Exact written roots activate only their path, in the roots and the carried roots' clause
    # alike: the roots' `act` contains the clause's for every root, or the first head could assume
    # real runs away.
    wrt = [b for f, s_, b, a in by_name.get('watched_aliasing_loop_root_tag', []) if f == 'aliasing_watched.rs']
    if len(wrt) != 1 or not re.search(
            r'fn watched_aliasing_loop_root_tag\(tag: u8, is_write: bool, exact: bool\)',
            code(glue['aliasing_watched.rs'])) or \
            'let below = m::watched_loop_root_below(s, tag); let actives = if exact { below } else if tag == '\
            'm::WATCHED_ROOT_TAG || tag == m::WATCHED_ROOT_CELL_TAG { m::WATCHED_ALL_SLOTS } else { '\
            'm::watched_holders(s, below) }; (below, m::WATCHED_ALL_SLOTS, actives) });' not in wrt[0] or \
            'wcalls!(loop_common &= below as u64); wcalls!(loop_inits |= below as u64); if is_write { '\
            'wcalls!(loop_writers &= below as u64); wcalls!(loop_actives |= actives as u64); } }' not in wrt[0] or \
            wrt[0].count('exact') != 1:
        errors.append('aliasing_watched.rs: watched_aliasing_loop_root_tag narrows a written root other than '
                      'where every use is exact, or its fold changed (rule 342)')
    for n in ('watched_aliasing_loop_root_ptr', 'watched_aliasing_loop_root_range'):
        b = [(s_, b) for f, s_, b, a in by_name.get(n, []) if f == 'aliasing_watched.rs']
        if len(b) != 1 or code(b[0][1]).count('watched_aliasing_loop_root_tag(tag, is_write, exact);') != 1:
            errors.append(f'aliasing_watched.rs: {n} does not pass the root\'s flag on (rule 342)')
            continue
        names, has_mut = params(code(b[0][0]))
        if 'exact' not in names or has_mut or rebound(code(b[0][1]), names) or \
                len(re.findall(r'\bexact\b', code(b[0][1]))) != 1:
            errors.append(f'aliasing_watched.rs: {n} binds the root\'s flag (or another input) again, or reads '
                          'it other than to pass it on (rule 342)')
    tbl = code(glue['aliasing.rs'])
    if 'fn aliasing_loop_root_tag(tag: u8, is_write: bool, _exact: bool)' not in tbl or \
            tbl.count('aliasing_loop_root_tag(tag, is_write, exact);') != 2:
        errors.append('aliasing.rs: the tag-table monitor\'s roots do not take the flag, or read it (rule 342)')
    fcons = fm_fns.get('fp_loop_consistent', [''])[0]
    if 'let act = if exact { below & 3 } else if tag == WATCHED_ROOT_TAG { WATCHED_ALL_SLOTS } else { '\
            'watched_holders(e, below & 3) };' not in fcons:
        errors.append('aliasing_footprint_monitor.rs: the carried roots\' clause does not take the roots\' rule '
                      'for exact roots, so the first head can assume it false (rule 342)')
    lowering_rt = match_arm(ca, 'Action::LoopRoots { all, tags, mut objects, globals, globals_write, carried } => {')
    lrt = code(lowering_rt or '')
    if 'for (tag, is_write, ptr, exact, parts) in tags {' not in lrt or \
            'let exact_operand = bool_operand(exact);' not in lrt or \
            lrt.count('exact_operand') != 4 or 'bool_operand(true)' in lrt:
        errors.append('check_aliasing.rs: a root call does not get its element\'s exact (rule 342)')
    if rebound(lrt.replace('for (tag, is_write, ptr, exact, parts) in tags {', '', 1),
               ['exact', 'exact_operand', 'tags', 'whole']) != ['exact_operand', 'whole'] or \
            len(re.findall(r'\bexact\b', lrt)) != 3 or lrt.count('let whole = ') != 1 or \
            lrt.count('let exact_operand = ') != 1:
        errors.append('check_aliasing.rs: the roots\' lowering binds an element\'s exact again, or reads it other '
                      'than for the root calls (rule 342)')
    entry_check = ('if let Some((roots, masks, consistent)) = entry_roots.get(&snapshot) { '
                   'actions.push(roots.clone()); actions.push(Action::FpLoopMasks { common: *masks }); '
                   'actions.extend(consistent.iter().cloned()); }')
    cons = ('let consistent = |check: bool| -> Vec<Action> { carried_roots .iter() .map(|(tag_local, is_write, ptr, '
            'exact)| Action::FpLoopConsistent { snapshot, masks, tag_local: *tag_local, ptr: ptr.clone(), is_write: '
            '*is_write, check, exact: *exact, }) .collect() };')
    if c_ca.count(entry_check) != 1 or \
            c_ca.count('entry_roots.insert(snapshot, (roots.clone(), masks, consistent(true)));') != 1 or \
            c_ca.count('entry_roots.insert(') != 1 or c_ca.count('entry_roots.get(') != 1 or \
            c_ca.count(cons) != 1 or c_ca.count('consistent(true)') != 2 or \
            c_ca.count('consistent(false)') != 1 or 'head_consistent = consistent(false);' not in c_ca or \
            c_ca.count(entry_check) and c_ca.find(entry_check) < c_ca.find('for (pred, snapshot, carried) in '
                                                                         'entry_snapshots {'):
        errors.append('check_aliasing.rs: where a loop that carries pointers starts, its carried roots\' clauses '
                      'are not checked after the masks are recorded (rule 342)')
    if 'let ok = body.new_local(Ty::bool_ty(), span, Mutability::Mut); body.insert_call(&model, source, position, '\
            'args, Place::from(ok)); if check { body.insert_check( &self.pass.unknown_check_type, source, position, '\
            'Some(ok), MSG_LOOP_CARRIED_ROOTS, ); } }' not in lfc_all(c_ca):
        errors.append('check_aliasing.rs: a carried root\'s clause with `check` is not a failing check '
                      '(rule 342)')
    if '.filter_map(|(tag, is_write, ptr, exact, _)| match tag { TagValue::Local(local) if '\
            'carried_tags.contains(local) => { Some((*local, *is_write, ptr.clone(), *exact)) }' not in c_ca or \
            'exact: *exact, })' not in c_ca:
        errors.append('check_aliasing.rs: a carried root\'s clause does not get the exact of its element of the '
                      'roots (rule 342)')
    i_fc = c_ca.find('Action::FpLoopConsistent { snapshot, masks, tag_local, ptr, is_write, check, exact, } => {')
    lfc = block_at(c_ca, i_fc + 80) if i_fc >= 0 else ''
    if 'args.push(bool_operand(is_write, span)); args.push(bool_operand(check, span)); '\
            'args.push(bool_operand(exact, span));' not in lfc or c_ca.count('Action::FpLoopConsistent {') != 2:
        errors.append('check_aliasing.rs: the clause\'s lowering does not pass the flag last (rule 342)')
    lr = [b for n, s_, b, p in functions(ca) if n == 'loop_roots']
    if len(lr) != 1 or 'if carried.contains(&local) { match tags.iter_mut().find(|(known, ..)| *known == '\
            'TagValue::Local(local)) { Some((_, write, all_exact, known_parts)) => { *write |= is_write; '\
            '*all_exact = false; *known_parts = None; } None => tags.push((TagValue::Local(local), is_write, false, '\
            'None)), } }' not in code(lr[0]):
        errors.append('check_aliasing.rs: a carried pointer\'s root can be exact (rule 342)')

    # 340. The loop clauses' premise (4): the first head meets `FpLoopConsistent`. At the entry of a loop
    # that carries pointers, `LoopEntry` copies the state into the snapshot `e`; then come
    # `SaveLoopPtrs` (if any), `FpLoop { Entry }`, the roots `Action` recorded for the snapshot and
    # `FpLoopMasks`, which records the roots' fold in the entry's masks local, then each carried
    # root's `FpLoopConsistent` with `check` true; nothing else between them, and none of them writes
    # the monitor's state or a carried tag local. So the fold reads the entry state `e` and the
    # carried roots' tags there; every `FpLoopConsistent` takes its tag, pointer, kind and `exact`
    # from the same roots `Action` and reads those masks, with the same `below`; and the fold's
    # updates give each carried root's start tag the clause on `e`. The entry also checks the clauses
    # there (rule 342), so this premise is checked at run time as well as built in.
    c_ca = code(ca)
    ent = block_at(c_ca, c_ca.find('for (pred, snapshot, carried) in entry_snapshots {'))
    if ent != ('{ let mut actions = vec![Action::LoopEntry { snapshot }]; if let Some(saves) = loop_saves.get(&snapshot) '
               '{ let saves = saves.iter().map(|(ghost, ptr)| (*ghost, Operand::Copy(ptr.clone()))); '
               'actions.push(Action::SaveLoopPtrs { saves: saves.collect() }); } if let Some(carried) = carried { '
               'actions.push(Action::FpLoop { at: FpLoopAt::Entry, snapshot, carried }); } if let Some((roots, masks, '
               'consistent)) = entry_roots.get(&snapshot) { actions.push(roots.clone()); actions.push(Action::FpLoopMasks '
               '{ common: *masks }); actions.extend(consistent.iter().cloned()); } if let Some((closure, state, registers)) '
               '= invariants.get(&snapshot) { '
               'actions.extend(registers.clone()); actions.push(Action::FpInvariantEntry { closure: *closure, state: '
               '*state }); } work.push((SourceInstruction::Terminator { bb: pred }, actions, vec![])); }'):
        errors.append('check_aliasing.rs: the loop entry is not LoopEntry, SaveLoopPtrs, FpLoop at the entry, the '
                      'roots, FpLoopMasks and the carried roots\' clauses, in that order and with nothing between '
                      '(rule 340)')
    same_roots = ('let carried_roots: Vec<(Local, bool, Option<Place>, bool)> = match &roots { Action::LoopRoots { '
                  'tags, .. } => tags .iter() .filter_map(|(tag, is_write, ptr, exact, _)| match tag { '
                  'TagValue::Local(local) if carried_tags.contains(local) => { Some((*local, *is_write, ptr.clone(), '
                  '*exact)) } _ => None, }) .collect(), _ => vec![], }; let consistent = |check: bool| -> Vec<Action> { '
                  'carried_roots .iter() .map(|(tag_local, is_write, ptr, exact)| Action::FpLoopConsistent { snapshot, '
                  'masks, tag_local: *tag_local, ptr: ptr.clone(), is_write: *is_write, check, exact: *exact, }) '
                  '.collect() }; next_latches.push(( SourceInstruction::Terminator { bb: latch }, consistent(true), '
                  'vec![], )); head_consistent = consistent(false); entry_roots.insert(snapshot, (roots.clone(), masks, '
                  'consistent(true)));')
    if c_ca.count(same_roots) != 1 or c_ca.count('entry_roots.insert(') != 1 or \
            c_ca.count('Action::FpLoopConsistent {') != 2:
        errors.append('check_aliasing.rs: the carried roots\' clauses do not take their tags from the roots recorded '
                      'for the entry, or read other masks (rule 340)')
    # The entry's actions write no monitor state and no carried tag local.
    le = c_ca[c_ca.find('Action::LoopEntry { snapshot } => {'):]
    le = le[:le.find('Action::LoopHead {')]
    if le.strip() != ('Action::LoopEntry { snapshot } => { let model = self.model(KaniModel::AliasingLoopEntry, vec![]); '
                      'let ptr = body.insert_assignment( Rvalue::AddressOf(RawPtrKind::Mut, Place::from(snapshot)), '
                      'source, position, ); let ret = unit_place(body, span); body.insert_call( &model, source, '
                      'position, vec![Operand::Move(Place::from(ptr))], ret, ); }'):
        errors.append('check_aliasing.rs: LoopEntry does more than copy the state into its snapshot (rule 340)')
    slp_at = c_ca.find('Action::SaveLoopPtrs { saves } => {')
    slp = block_at(c_ca, slp_at + len('Action::SaveLoopPtrs { saves } => ')) if slp_at >= 0 else ''
    if 'insert_call' in slp or re.findall(r'assign_to\(\s*(Place::from\(\w+\))', slp) != ['Place::from(ghost)']:
        errors.append('check_aliasing.rs: SaveLoopPtrs writes other than its ghost locals (rule 340)')
    ifl_text = block_at(c_ca, c_ca.find('fn insert_fp_loop('))
    after_head = ifl_text[ifl_text.find('if at == FpLoopAt::HeadAfter {'):]
    dests = re.findall(r'body\.insert_call\(\s*&\w+,\s*source,\s*position,\s*[^;]*?,\s*(Place::from\(\*?\w+\)|ret)\s*,?\s*\)', after_head)
    if not dests or any(d not in ('ret', 'Place::from(code)', 'Place::from(key)', 'Place::from(*held)', 'Place::from(ok)')
                        for d in dests) or 'let key = if at == FpLoopAt::Entry { lc.entry_keys[index] } else { ' \
            'body.new_local(u8_ty, span, Mutability::Not) };' not in after_head:
        errors.append(f'check_aliasing.rs: FpLoop at the entry writes other than its codes, keys and held relations: '
                      f'{dests} (rule 340)')
    for n, want in [
        ('watched_fp_loop_clause', '{ if wfp_calls!(spec) != 0 { return 0; } let s = wfp_m!(); let obj = '
         'super::mem::pointer_object(ptr as *const u8); let in_tracked = (obj != 0) & (obj == s.tracked_object_id); let '
         'known = !in_tracked | watched_m::watched_fp_own_tag(s, tag); let usable = watched_m::watched_fp_usable(s, tag, '
         'is_write); if check { if !known { 1 } else if !usable { 2 } else { 0 } } else { super::assume(known & usable); 0 '
         '} }'),
        ('watched_fp_loop_masks', '{ ( wfp_calls!(loop_common), wfp_calls!(loop_writers), wfp_calls!(loop_actives), '
         'wfp_calls!(loop_inits), ) }'),
    ]:
        if fpb.get(n, '').strip() != want:
            errors.append(f'aliasing_footprint.rs: {n} is not the reviewed read of the entry state (rule 340)')
    # The roots' fold, whole: its start, each root's update with `below`, a root object's.
    wtb2 = {n: b for n, lst in by_name.items() for f, s_, b, a in lst if f == 'aliasing_watched.rs'}
    for n, want in [
        ('watched_aliasing_loop_roots', '{ let every = wrun!(m, _s, { m::WATCHED_ALL_SLOTS }) as u64; wcalls!(loop_common '
         '= if all { 0 } else { every }); wcalls!(loop_writers = if all { 0 } else { every }); wcalls!(loop_actives = if '
         'all { every } else { 0 }); wcalls!(loop_inits = if all { every } else { 0 }); }'),
        ('watched_aliasing_loop_root_tag', '{ let (below, every, actives) = wrun!(m, s, { if tag == m::WATCHED_UNKNOWN_TAG '
         '|| tag == m::WATCHED_OTHER_TAG { return; } let below = m::watched_loop_root_below(s, tag); let actives = if '
         'exact { below } else if tag == m::WATCHED_ROOT_TAG || tag == m::WATCHED_ROOT_CELL_TAG { m::WATCHED_ALL_SLOTS } '
         'else { m::watched_holders(s, below) }; (below, m::WATCHED_ALL_SLOTS, actives) }); if below > every { '
         'wcalls!(loop_common = 0); wcalls!(loop_writers = 0); wcalls!(loop_actives = every as u64); '
         'wcalls!(loop_inits = every as u64); return; } wcalls!(loop_common &= below as u64); wcalls!(loop_inits |= '
         'below as u64); if is_write { wcalls!(loop_writers &= below as u64); wcalls!(loop_actives |= actives as u64); '
         '} }'),
        ('watched_aliasing_loop_root_ptr', '{ let obj = super::mem::pointer_object(ptr as *const u8); let tracked = '
         'wrun!(m, s, { s.tracked_object_id }); if obj == tracked { watched_aliasing_loop_root_tag(tag, is_write, exact); } '
         '}'),
        ('watched_aliasing_loop_root_range', '{ let thin = ptr as *const u8; let obj = super::mem::pointer_object(thin); '
         'let covers = match super::mem::checked_size_of_raw(ptr) { Some(size) => { let offset = '
         'super::mem::pointer_offset(thin); wrun!(m, s, { m::watched_covers(s, obj, offset, size) }) } None => obj == '
         'wrun!(m, s, { s.tracked_object_id }), }; if covers { watched_aliasing_loop_root_tag(tag, is_write, exact); } }'),
        ('watched_aliasing_loop_root_object', '{ let obj = super::mem::pointer_object(ptr); let offset = '
         'super::mem::pointer_offset(ptr); let (covers, every) = wrun!(m, s, { (m::watched_covers(s, obj, offset, size), '
         'm::WATCHED_ALL_SLOTS) }); if covers { wcalls!(loop_common = 0); if is_write { wcalls!(loop_writers = 0); '
         'wcalls!(loop_actives = every as u64); } } }'),
    ]:
        if wtb2.get(n, '').strip() != want:
            errors.append(f'aliasing_watched.rs: {n} is not the reviewed fold of the roots (rule 340)')
    mm_fns = {}
    for nn, ss, bb, pp in functions(read(os.path.join(SRC, 'aliasing_watched_monitor_m.rs'))):
        mm_fns.setdefault(nn, []).append(code(bb).strip())
    if mm_fns.get('watched_loop_root_below') != ['{ if tag > WATCHED_LAST_TAG { 64 } else if s.tree_count != 0 && '
                                                 'watched_tree_of(s, tag) != 0 { 64 } else { watched_below(tag) } }']:
        errors.append('aliasing_watched_monitor_m.rs: watched_loop_root_below is not watched_below for a tag of the '
                      'allocation\'s own tree (rule 340)')
    for table, watched in (('AliasingLoopEntry', 'WatchedLoopEntry'), ('AliasingLoopRoots', 'WatchedLoopRoots'),
                           ('AliasingLoopRootTag', 'WatchedLoopRootTag'), ('AliasingLoopRootPtr', 'WatchedLoopRootPtr'),
                           ('AliasingLoopRootRange', 'WatchedLoopRootRange'),
                           ('AliasingLoopRootObject', 'WatchedLoopRootObject')):
        if f'(KaniModel::{table}, KaniModel::{watched}),' not in c_ca:
            errors.append(f'check_aliasing.rs: the watched-tag monitor does not replace {table} (rule 340)')

    # 344. The checks of a loop's clauses where the loop starts and where an iteration ends.
    c_ca = code(ca)
    for pin, what in [
        ('let whole = matches!(&tag, TagValue::Local(local) if carried.contains(local));',
         'the carried pointers among the roots'),
        ('(Some(ptr), Some(parts)) if !whole => {', 'the per-part ranges only for a pointer it does not carry'),
        ('let root = if !whole && (ptr_ty.kind().is_ref() || (exact && ptr_ty.kind().is_raw_ptr())) '
         '{ KaniModel::AliasingLoopRootRange } else { KaniModel::AliasingLoopRootPtr };',
         'the pointee range only for a pointer it does not carry'),
        ('let check = at != FpLoopAt::HeadAfter;', 'the clause checks where the loop starts and where an iteration ends'),
        ('body.insert_call(&model, source, position, args, Place::from(code)); if check { for (bad, msg) in '
         '[(1, MSG_LOOP_CARRIED_KNOWN), (2, MSG_LOOP_CARRIED_USABLE)] { let bad = body.new_uint_operand(bad, '
         'UintTy::U8, span); let ok = body.insert_binary_op( BinOp::Ne, Operand::Copy(Place::from(code)), bad, '
         'source, position, ); body.insert_check( &self.pass.unknown_check_type, source, position, Some(ok), msg, '
         '); } }', 'the checks of the carried pointers\' known and usable'),
        ('bool_operand(*with_w, span), bool_operand(check, span), ]; body.insert_call(&model, source, position, '
         'args, Place::from(ok)); if check { body.insert_check( &self.pass.unknown_check_type, source, position, '
         'Some(ok), MSG_LOOP_CARRIED_RELATION, ); }', 'the check of the relations clause'),
        ('args.push(bool_operand(check, span)); args.push(bool_operand(exact, span)); let ok = '
         'body.new_local(Ty::bool_ty(), span, Mutability::Mut); body.insert_call(&model, source, position, args, '
         'Place::from(ok)); if check { body.insert_check( &self.pass.unknown_check_type, source, position, '
         'Some(ok), MSG_LOOP_CARRIED_ROOTS, ); }', 'the check of the carried roots\' clause'),
    ]:
        if c_ca.count(pin) != 1:
            errors.append(f'check_aliasing.rs: the loop\'s lowering lacks {what} (rule 344)')
    lh = [b for _, _, b, _ in by_name.get('watched_aliasing_loop_head', [])]
    if len(lh) != 1 or not lh[0].endswith('(common, writers, actives, inits) }') or \
            ('let (common, writers, actives, inits) = ( wcalls!(loop_common), wcalls!(loop_writers), '
             'wcalls!(loop_actives), wcalls!(loop_inits) & outer_inits, );') not in lh[0]:
        errors.append('aliasing_watched.rs: watched_aliasing_loop_head does not return the masks it gave the '
                      'monitors\' heads (rule 344)')

    # 345. Every loop check's message is expected by a test.
    def messages(text):
        return {m.group(1): re.sub(r'\\\n\s*', '', m.group(2))
                for m in re.finditer(r'const (MSG_[A-Z_0-9]+): &str = "((?:[^"\\]|\\.)*)";', text, re.S)}
    loop_msgs = {n: t for n, t in messages(ca).items() if n.startswith(('MSG_LOOP_', 'MSG_INV_ALIAS_'))}
    loop_msgs.update({n: t for n, t in messages(read(os.path.join(SRC, 'aliasing_footprint.rs'))).items()
                      if n == 'MSG_FP_LOOP_UNGATED'})
    exempt = {'MSG_LOOP_BACK_EDGE', 'MSG_INV_ALIAS_NO_CALL'}
    if not exempt <= set(loop_msgs) or 'MSG_FP_LOOP_UNGATED' not in loop_msgs:
        errors.append('the loop checks that rule 345 names are not all messages of the sources (rule 345)')
    expected_lines = []
    for d in ('tests/expected', 'tests/script-based-pre'):
        for dirpath, _, files in os.walk(os.path.join(root, d)):
            for f in files:
                if f.endswith('.expected') or f == 'expected':
                    expected_lines += [l.strip() for l in open(os.path.join(dirpath, f), errors='replace')]

    def shared(a, b):
        n = 0
        while n < min(len(a), len(b)) and a[n] == b[n]:
            n += 1
        return n
    for name, text in sorted(loop_msgs.items()):
        if name in exempt:
            continue
        need = max(shared(text, t) for n, t in loop_msgs.items() if n != name) + 1
        if not any(text in line or (len(r) >= need and text.startswith(r))
                   for line in expected_lines
                   for r in [line[len('Failed Checks: '):] if line.startswith('Failed Checks: ') else line]):
            errors.append(f'{name}: no test expects the message of this loop check (rule 345)')

    for e in errors:
        print('error:', e)
    print('check_loop_sites:', 'ok' if not errors else f'{len(errors)} errors')
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
