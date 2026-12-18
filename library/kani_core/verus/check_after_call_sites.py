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
  7. the hooks' idle shortcut (`fp_idle`) holds only in the state's initial value: `idle` starts true and only
     `fp_end_idle` changes it (to false); `wfp!()` calls `fp_end_idle()` before it takes the reference; nothing but
     `wfp!()`, `fp_idle`, `fp_end_idle` and `fp_expose_stop` names `WATCHED_FP`; and its initial value has the depth
     0, no assume mode, no stub, no havocked loop, no lifted gate and a fresh `FpAfterCall`, the values for which the
     hooks that start with `if fp_idle()` return what they return there.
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
    # 7. The idle shortcut.
    fp = 'aliasing_footprint.rs'
    t = code(texts[fp])
    m = re.search(r'macro_rules!\s+wfp\s*\{(.*?)\n        \}', t, re.S)
    wfp_body = m.group(1) if m else ''
    k, r = wfp_body.find('fp_end_idle();'), wfp_body.find('&raw mut WATCHED_FP')
    if not m or k < 0 or r < 0 or k > r:
        errors.append(f'{fp}: wfp!() does not call fp_end_idle() before it takes the reference')
    allowed = {'fp_idle', 'fp_end_idle', 'fp_expose_stop'}
    spans = [(t.find(b), t.find(b) + len(b), n) for n, b in [(n, code(b)) for n, b in fns[fp]] if n in allowed]
    for x in re.finditer(r'\bWATCHED_FP\b', t):
        i = x.start()
        if (m and m.start() <= i < m.end()) or t[:i].rstrip().endswith('static mut'):
            continue
        if not any(a <= i < e for a, e, _ in spans):
            errors.append(f'{fp}: WATCHED_FP named outside wfp!(), fp_idle, fp_end_idle and fp_expose_stop '
                          f'(at offset {i})')
    for f in glue:
        if f != fp and re.search(r'\bWATCHED_FP\b', code(texts[f])):
            errors.append(f'{f}: names WATCHED_FP (only {fp} may)')
    for x in re.finditer(r'\bidle\s*=(?!=)\s*([^;}]*)[;}]', t):
        owner = [n for a, e, n in spans if a <= x.start() < e]
        if owner != ['fp_end_idle'] or x.group(1).strip() != 'false':
            errors.append(f'{fp}: sets idle to {x.group(1).strip()} outside fp_end_idle')
    init = re.search(r'static\s+mut\s+WATCHED_FP\s*:\s*FootprintState\s*=\s*FootprintState\s*\{(.*?)\n        \};', t, re.S)
    want = [r'\bidle:\s*true\b', r'\bdepth:\s*0\b', r'\bassume:\s*false\b', r'\bstubbed:\s*false\b',
            r'\bloop_havocked:\s*false\b', r'\blift_gate:\s*false\b',
            r'\bafter_call:\s*watched_m::FpAfterCall\s*\{\s*touched:\s*false,\s*post:\s*false,\s*saved_post:\s*false,'
            r'\s*allocated:\s*false\s*\}']
    for w in want:
        if not init or not re.search(w, init.group(1)):
            errors.append(f'{fp}: the initial WATCHED_FP lacks {w}, which the idle shortcut relies on')
    for n in notes:
        print('note:', n)
    for e in errors:
        print('error:', e)
    print('check_after_call_sites:', 'ok' if not errors else f'{len(errors)} errors')
    return 1 if errors else 0

if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
