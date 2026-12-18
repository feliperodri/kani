#!/usr/bin/env python3
"""Check, on Kani's library source, where the functions of the proof's harness after its call are
called (`watched_fp_after_call_*`; the script-based test `aliasing_after_call_sites` runs this).

usage: check_after_call_sites.py <library/kani_core/src>

Verus proves these functions of `aliasing_footprint_monitor.rs` (`watched_fp_after_call_*`, the tag
store's epochs) against the statement of `theorem_after_call`. What it cannot see is which glue functions
call them. This script checks that on the source:
  1. every function that applies an access or a deallocation to the monitor's state
     (`watched_access_hint`, `watched_dealloc_hint`, not on the proof's simulation `f.sim`) calls
     `fp_after_call_event()` before it;
  2. every function that ends a protector (`watched_end_protector`) calls `fp_after_call_end(` before it;
  3. every function that makes a new borrow (`watched_new_borrow_hint`) calls `fp_after_call_borrow(`
     before it, but the keeps (`fp_keep_new`, the model's `Keep`), which must not:
     in post mode `post_step` keeps a kept tag known where its source is;
  4. the loop entry calls `fp_after_call_touch()`; the call's entry, return and allocation call
     `watched_fp_after_call_enter` (whose result, post mode from an earlier call, makes the call fail as
     undecided before the havoc), `watched_fp_after_call_leave` (with `aliasing_forget_all` and the
     returned tags forgotten) and `watched_fp_after_call_alloc`;
  5. nothing outside `aliasing_footprint_monitor.rs` reads or writes `FpAfterCall`'s fields, and `after_call` is
     assigned only from `watched_fp_after_call_new()`;
  6. the tag store computes its epochs and fields with the checked functions;
  7. the hooks' idle shortcut (`fp_idle`): (a) `fp_idle`, `fp_end_idle` and `fp_expose_stop` are exactly an
     in-place read of `idle`, an in-place write of `false` to it and an in-place read of two flags; (b) the `wfp`
     macro is exactly `fp_end_idle();` then the reference; (c) nothing else names `WATCHED_FP`; (d) `idle` appears
     only as the field, its initial `true` and in those two functions; (e) no whole state is built or written
     outside the static's initializer; so `idle` holds only while the state has its initial value. (f) The ten hooks
     with an early return start with `if fp_idle() { <their listed answer> }`, and no other function tests the flag;
     (g) every field they read, and the footprint functions they call, has its listed initial value in the
     initializer, so a new field fails until someone checks the answers against it; (h) the four wrappers that
     skip the hooks bind `let fp = !fp_idle();` once, before their first hook, and call each hook only as
     `fp && hook(` or inside `if fp {`. That an early return is its hook's answer in the initial state is by
     reading: the answers and the fields they depend on are listed together here.
Exit status 0 when every check holds."""
import re, sys, os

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
        out.append((m.group(1), text[i:j + 1]))
    return out

def code(body):
    """The body without comments."""
    return re.sub(r'//[^\n]*', '', body)

def main(src):
    errors, notes = [], []
    glue = ['aliasing_watched.rs', 'aliasing_footprint.rs', 'aliasing.rs']
    texts = {f: open(os.path.join(src, f)).read() for f in glue}
    fns = {f: functions(texts[f]) for f in glue}

    def require_before(f, name, body, call, front, exempt=None):
        b = code(body)
        for m in re.finditer(re.escape(call), b):
            arg = b[m.end():m.end() + 20]
            if exempt and arg.lstrip().startswith(exempt):
                continue
            k = b.find(front)
            if k < 0 or k > m.start():
                errors.append(f'{f}: {name} calls {call.rstrip("(")} without {front} before it')

    for f in glue:
        for name, body in fns[f]:
            if name.startswith('watched_access_hint') or name.startswith('watched_dealloc_hint'):
                continue
            require_before(f, name, body, 'watched_access_hint(', 'fp_after_call_event()', '&mut f.sim')
            require_before(f, name, body, 'watched_dealloc_hint(', 'fp_after_call_event()', '&mut f.sim')
            require_before(f, name, body, 'watched_end_protector(', 'fp_after_call_end(')
            if 'watched_new_borrow_hint(' in code(body):
                if name == 'fp_keep_new':
                    if 'fp_after_call_borrow(' in code(body) or 'fp_after_call_event()' in code(body):
                        errors.append(f'{f}: fp_keep_new calls fp_after_call_borrow or fp_after_call_event, '
                                      'which the model\'s Keep does not (post_step)')
                    else:
                        notes.append(f'{f}: fp_keep_new (the keeps) makes a new borrow '
                                     'without fp_after_call_borrow, as the model\'s Keep does')
                else:
                    require_before(f, name, body, 'watched_new_borrow_hint(', 'fp_after_call_borrow(')

    def body_of(f, name):
        for n, b in fns[f]:
            if n == name:
                return code(b)
        errors.append(f'{f}: no function {name}')
        return ''

    def need(f, name, *calls):
        b = body_of(f, name)
        for c in calls:
            if c not in b:
                errors.append(f'{f}: {name} does not call {c}')

    need('aliasing_watched.rs', 'watched_aliasing_loop_entry', 'fp_after_call_touch()')
    need('aliasing_footprint.rs', 'watched_fp_enter', 'watched_fp_after_call_enter(', 'aliasing_forget_all()')
    need('aliasing_footprint.rs', 'watched_fp_leave', 'watched_fp_after_call_leave(', 'aliasing_forget_all()',
         'ret_tags = [UNKNOWN_TAG; MAX_RET_TAGS]')
    need('aliasing_footprint.rs', 'watched_fp_alloc', 'watched_fp_after_call_alloc(')
    need('aliasing_footprint.rs', 'fp_after_call_event', 'watched_fp_after_call_event(')
    need('aliasing_footprint.rs', 'fp_after_call_touch', 'watched_fp_after_call_touch(')
    need('aliasing_footprint.rs', 'fp_after_call_end', 'watched_fp_after_call_end(')
    need('aliasing_footprint.rs', 'fp_after_call_borrow', 'watched_fp_after_call_borrow(')
    need('aliasing.rs', 'epoch_of', 'watched_epoch_sum(')
    need('aliasing.rs', 'aliasing_forget_all', 'watched_epoch_next(')
    need('aliasing.rs', 'aliasing_forget_tags', 'watched_epoch_next(')
    need('aliasing.rs', 'aliasing_store_tag', 'watched_tag_record(')
    need('aliasing.rs', 'aliasing_load_tag', 'watched_tag_accept(')
    need('aliasing_watched.rs', 'watched_aliasing_store_tag', 'watched_tag_record(')

    # A top-level call after one that left the harness in post mode fails as undecided, before
    # the havoc: the result of `watched_fp_after_call_enter` (the flags' post mode) guards an
    # `unsupported` that comes before `watched_fp_havoc(`.
    b = body_of('aliasing_footprint.rs', 'watched_fp_enter')
    m = re.search(r'let\s+(\w+)\s*=\s*watched_m::watched_fp_after_call_enter\(&mut f\.after_call\)\s*;', b)
    if not m:
        errors.append('aliasing_footprint.rs: watched_fp_enter does not bind watched_fp_after_call_enter\'s '
                      'result')
    else:
        g = re.search(r'if\s+' + m.group(1) + r'\s*\{\s*super::unsupported\(', b[m.end():])
        h = b.find('watched_fp_havoc(', m.end())
        if not g or h < 0 or m.end() + g.start() > h:
            errors.append('aliasing_footprint.rs: watched_fp_enter does not fail as undecided, '
                          'before the havoc, when an earlier call left post mode')

    for f in glue:
        t = code(texts[f])
        for m in re.finditer(r'\.after_call\.(touched|post|saved_post|allocated)\b', t):
            errors.append(f'{f}: reads or writes FpAfterCall::{m.group(1)} directly')
        for m in re.finditer(r'\.after_call\s*=(?!=)\s*([^;]*);', t):
            if m.group(1).strip() != 'watched_m::watched_fp_after_call_new()':
                errors.append(f'{f}: assigns after_call from {m.group(1).strip()}')
        # The call buffer is written in place, `calls!(generation = value)` (the assignment's
        # value ends before the macro's closing parenthesis), or through a reference to it,
        # `calls!().generation = value`.
        for m in re.finditer(r'generation\s*=(?!=)\s*([^;]*);', t):
            rhs = m.group(1).strip()
            if t[:m.start()].rstrip().endswith('calls!(') and rhs.endswith(')'):
                rhs = rhs[:-1].strip()
            if rhs not in ('0', 'watched_m::watched_epoch_next(calls!(generation))',
                           'watched_m::watched_epoch_next(calls!().generation)'):
                errors.append(f'{f}: sets the generation to {rhs}')
        for name, body in fns[f]:
            for m in re.finditer(r'shadow_set\([^;]*FIELD_EPOCH\s*,', code(body)):
                if name != 'aliasing_forget_tags':
                    errors.append(f'{f}: {name} sets an object epoch')
    # 7. The idle shortcut (`fp_idle`): idle implies the initial state, and each early return is the answer of its
    # hook's body there. Each part below kills a way to break one of the two.
    fp = 'aliasing_footprint.rs'
    t = code(texts[fp])
    fpfns = {n: code(b) for n, b in fns[fp]}
    flat = lambda s: ' '.join(s.split())
    # 7a. The state's own accessors are exactly these: one in-place write of `idle` to false, two in-place reads.
    exact = {
        'fp_idle': '{ unsafe { WATCHED_FP.idle } }',
        'fp_end_idle': '{ unsafe { WATCHED_FP.idle = false }; }',
        'fp_expose_stop': '{ unsafe { WATCHED_FP.stubbed | WATCHED_FP.loop_havocked | WATCHED_PAST_LOOP_HEAD } }',
    }
    for name, want in exact.items():
        if flat(fpfns.get(name, '')) != want:
            errors.append(f'{fp}: {name} is not exactly `{want}` (rule 7)')
    # 7b. `wfp!()` is exactly: end the idle state, then take the reference.
    m = re.search(r'macro_rules!\s+wfp\s*\{\s*\(\)\s*=>\s*(\{\{.*?\}\})\s*;\s*\}', t, re.S)
    want = '{{ fp_end_idle(); unsafe { &mut *(&raw mut WATCHED_FP) } }}'
    if not m or flat(m.group(1)) != want:
        errors.append(f'{fp}: the wfp macro is not exactly `{want}` (rule 7)')
    # 7c. Nothing else names the state: the macro, the three accessors and the static's definition only, and no other
    # glue file.
    spans = [(t.find(b), t.find(b) + len(b), n) for n, b in fpfns.items() if n in exact]
    for x in re.finditer(r'\bWATCHED_FP\b', t):
        i = x.start()
        if (m and m.start() <= i < m.end()) or t[:i].rstrip().endswith('static mut'):
            continue
        if not any(a <= i < e for a, e, _ in spans):
            errors.append(f'{fp}: WATCHED_FP named outside wfp!(), fp_idle, fp_end_idle and fp_expose_stop '
                          f'(at offset {i}; rule 7)')
    for f in glue:
        if f != fp and re.search(r'\bWATCHED_FP\b', code(texts[f])):
            errors.append(f'{f}: names WATCHED_FP (only {fp} may; rule 7)')
    # 7d. `idle` appears only as the field, its initial value and in the two accessors: no other write of it (plain,
    # compound or through a pointer) and no state built with it.
    decl = re.search(r'pub struct FootprintState\s*\{(.*?)\n        \}', t, re.S)
    init = re.search(r'static\s+mut\s+WATCHED_FP\s*:\s*FootprintState\s*=\s*FootprintState\s*\{(.*?)\n        \};', t, re.S)
    own = [(decl.start(1), decl.end(1))] if decl else []
    own += [(init.start(1), init.end(1))] if init else []
    own += [(a, e) for a, e, n in spans if n in ('fp_idle', 'fp_end_idle')]
    for x in re.finditer(r'\bidle\b', t):
        if not any(a <= x.start() < e for a, e in own) and not t[max(0, x.start() - 3):x.start()].endswith('fp_'):
            errors.append(f'{fp}: idle named outside its field, its initial value, fp_idle and fp_end_idle '
                          f'(at offset {x.start()}; rule 7)')
    # 7e. No whole state is written: `FootprintState {` only in the struct and the static, no `*f =` or `*wfp!() =`.
    for x in re.finditer(r'\bFootprintState\s*\{', t):
        if not (decl and x.start() < decl.start(1) and x.end() >= decl.start(1) - 1) and not \
                (init and init.start() <= x.start() < init.start(1)):
            errors.append(f'{fp}: builds a FootprintState outside its definition and the static (rule 7)')
    for x in re.finditer(r'\*\s*(?:f|wfp!\(\))\s*=(?!=)', t):
        errors.append(f'{fp}: writes the whole footprint state (at offset {x.start()}; rule 7)')
    # 7f. Each hook starts with its early return, whose answer is the one its body computes from the initial state
    # (the fields of 7g, by reading); a change of an answer or a new hook fails here until it is checked.
    hooks = {
        'fp_after_call_event': 'return false;', 'fp_after_call_touch': 'return;', 'fp_after_call_end': 'return false;',
        'fp_after_call_borrow': 'return false;', 'fp_wild_undecided': 'return false;', 'fp_assume_result': 'return;',
        'fp_unknown_entry_retag': 'return;', 'fp_free_undecided': 'return false;', 'fp_note_int_pointer': 'return;',
        'fp_in_proof': 'return false;',
    }
    for name, ret in hooks.items():
        if not flat(fpfns.get(name, '')).startswith('{ if fp_idle() { ' + ret + ' }'):
            errors.append(f'{fp}: {name} does not start with `if fp_idle() {{ {ret} }}` (rule 7)')
    for name, body in fpfns.items():
        if name not in hooks and name not in exact and 'fp_idle()' in body:
            errors.append(f'{fp}: {name} tests fp_idle() but is not one of rule 7\'s hooks')
    # 7g. Every field that the hooks read, and the footprint functions they call, has its listed initial value: a
    # new field read fails here until someone checks the early returns against it.
    initial = {
        'depth': r'0', 'stubbed': r'false', 'loop_havocked': r'false', 'assume': r'false', 'pre_unknown': r'false',
        'freed': r'false', 'lift_gate': r'false', 'real_wt': r'false', 'real_args': r'false',
        'after_call': r'watched_m::FpAfterCall\s*\{\s*touched:\s*false,\s*post:\s*false,\s*saved_post:\s*false,\s*'
                      r'allocated:\s*false\s*\}',
    }
    if not init or not re.search(r'\bidle:\s*true\b', init.group(1)):
        errors.append(f'{fp}: the initial WATCHED_FP does not have idle: true (rule 7)')
    for name, want in initial.items():
        if not init or not re.search(r'\b' + name + r':\s*' + want + r'\s*,', init.group(1)):
            errors.append(f'{fp}: the initial WATCHED_FP does not have {name}: {want} (rule 7)')
    seen, todo = set(), list(hooks)
    while todo:
        name = todo.pop()
        if name in seen or name not in fpfns:
            continue
        seen.add(name)
        body = fpfns[name]
        for field in set(re.findall(r'(?:\bf|wfp!\(\))\.(\w+)', body)):
            if field not in initial:
                errors.append(f'{fp}: {name} reads the footprint state\'s {field}, which rule 7 does not list '
                              'with its initial value')
        todo += [c for c in re.findall(r'\b(fp_\w+)\(', body) if c not in exact]
    # 7h. The four wrappers that skip the hooks test the flag once, `let fp = !fp_idle();`, before their first
    # hook, and call each hook only as `fp && hook(` or inside `if fp {`.
    wrapped = ['fp_after_call_event', 'fp_wild_undecided', 'fp_assume_result', 'fp_after_call_borrow',
               'fp_unknown_entry_retag', 'fp_free_undecided', 'fp_after_call_end']
    wf = 'aliasing_watched.rs'
    wfns = {n: code(b) for n, b in fns[wf]}
    for name in ['watched_aliasing_access_bytes', 'watched_aliasing_new_borrow_bytes', 'watched_aliasing_dealloc',
                 'watched_aliasing_end_protector']:
        b = wfns.get(name, '')
        lets = [x.start() for x in re.finditer(r'\blet\s+fp\s*=', b)]
        good = [x.start() for x in re.finditer(r'\blet\s+fp\s*=\s*!\s*fp_idle\(\)\s*;', b)]
        calls = [x.start() for h in wrapped for x in re.finditer(r'\b' + h + r'\(', b)]
        if len(lets) != 1 or lets != good or not calls or min(calls) < lets[0]:
            errors.append(f'{wf}: {name} does not bind `let fp = !fp_idle();` once before its hooks (rule 7)')
            continue
        for i in calls:
            if b[:i].rstrip().endswith('fp &&'):
                continue
            depth, j = 0, i
            while j > 0:
                j -= 1
                if b[j] == '}': depth += 1
                elif b[j] == '{':
                    if depth == 0: break
                    depth -= 1
            if not re.search(r'\bif\s+fp\s*$', b[:j]):
                errors.append(f'{wf}: {name} calls a footprint hook outside `fp &&` and `if fp {{` (rule 7)')
    for n in notes:
        print('note:', n)
    for e in errors:
        print('error:', e)
    print('check_after_call_sites:', 'ok' if not errors else f'{len(errors)} errors')
    return 1 if errors else 0

if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
