#!/usr/bin/env python3
"""Check, on Kani's library source, where the keep's functions are called (the keep's logic is
out of the glue, in the verified file; the script-based test `aliasing_keep_sites` runs this).

usage: check_keep_sites.py <library/kani_core/src>

Verus proves `watched_fp_keep_new` (`aliasing_footprint_monitor.rs`) against the model's keep:
`theorem_stub_sound_mcode_k` in `watched_stub_code.rs`. What it cannot see is how the glue calls
it. This script checks that on the source:
  1. `fp_keep_new` computes the kept pointer's place and kind with `fp_keep_node`, draws the pick
     with `any_raw`, and returns `watched_fp_keep_new` on the monitor's state with them, with
     `kind == FP_KEEP_SHR` as `is_shared`, and nothing else;
  2. `watched_fp_keep` calls `fp_keep_new` only for a new borrow (after the `same(src)` and
     `same(ret)` cases), with the stub's `where` permission (`f.sk_where[k]`);
  3. the proof's record of a kept pointer (`watched_fp_kept`) computes its declared node with the
     same `fp_keep_node`, from the proof's `where` permission (`f.pk_where[k]`), so the node the
     stub lowers `W` to is the node the end check compares;
  4. the glue calls `watched_fp_keep_new` only in `fp_keep_new` and `watched_lower` nowhere, and
     the keep's functions make no new borrow of their own (`watched_new_borrow_hint`);
  5. the keep's end check (`watched_fp_keep_check`) fails as undecided for a kept tag the checks
     do not know, and for a new borrow (`keep_mut`, `keep_shr`) takes its verdict from
     `watched_fp_keep_verdict` with the snapshot's slots (`f.m1.chosen`), the kept tag
     (`f.pk_tag[k]`), the source's tag (`f.pk_src[k]`), the Cell flag and the declared node
     (`f.pk_node[k]`): undecided for a `Cell` below a `W` the body filled, the count of kept
     pointers below such a `W`, and `pk_ok`.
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
    """The body without comments, with whitespace collapsed."""
    return re.sub(r'\s+', ' ', re.sub(r'//[^\n]*', '', body))

def main(src):
    errors = []
    glue = ['aliasing_watched.rs', 'aliasing_footprint.rs', 'aliasing.rs']
    texts = {f: open(os.path.join(src, f)).read() for f in glue}
    fns = {f: functions(texts[f]) for f in glue}

    def body_of(f, name):
        for n, b in fns[f]:
            if n == name:
                return code(b)
        errors.append(f'{f}: no function {name}')
        return ''

    fp = 'aliasing_footprint.rs'
    # 1. fp_keep_new
    b = body_of(fp, 'fp_keep_new')
    expect = [
        r'let \(node, _, in_object, covers, in_cell\) = fp_keep_node\(ptr, kind, perm, where_perm, cell_mask, freeze\);',
        r'let pick: u8 = super::any_raw\(\);',
        r'watched_m::watched_fp_keep_new\( ?wfp_m!\(\), src, in_object, covers, in_cell, freeze, kind == FP_KEEP_SHR, node, pick,? ?\)',
    ]
    pos = 0
    for e in expect:
        m = re.search(e, b[pos:])
        if not m:
            errors.append(f'{fp}: fp_keep_new does not have, in order: {e}')
            break
        pos += m.end()
    stripped = b
    for e in expect:
        stripped = re.sub(e, '', stripped)
    if re.search(r'watched_m::|wfp_m!|wfp!|=', stripped.replace('==', '')):
        errors.append(f'{fp}: fp_keep_new does more than fp_keep_node, any_raw and watched_fp_keep_new')
    # 2. watched_fp_keep
    b = body_of(fp, 'watched_fp_keep')
    calls = [m.start() for m in re.finditer(r'\bfp_keep_new\(', b)]
    if len(calls) != 1:
        errors.append(f'{fp}: watched_fp_keep calls fp_keep_new {len(calls)} times, not once')
    else:
        i = calls[0]
        same_src = b.find('kind == FP_SAME_SRC')
        same_ret = b.find('kind == FP_SAME_RET')
        last_else = b.rfind('} else {', 0, i)
        if not (0 <= same_src < same_ret < last_else < i):
            errors.append(f'{fp}: watched_fp_keep calls fp_keep_new outside the new-borrow case')
        if not re.match(r'fp_keep_new\(src, ptr, kind, perm, f\.sk_where\[k\], cell_mask, freeze\)', b[i:]):
            errors.append(f'{fp}: watched_fp_keep calls fp_keep_new with other arguments')
    # 3. watched_fp_kept
    b = body_of(fp, 'watched_fp_kept')
    if not re.search(r'fp_keep_node\(ptr, kind, perm, f\.pk_where\[k\], cell_mask, freeze\)', b):
        errors.append(f'{fp}: watched_fp_kept does not compute the declared node with fp_keep_node '
                      'from the proof\'s where permission')
    if not re.search(r'f\.pk_node\[k\] = node;', b):
        errors.append(f'{fp}: watched_fp_kept does not record the declared node')
    # 4. the calls
    for f in glue:
        for name, body in fns[f]:
            c = code(body)
            if 'watched_fp_keep_new(' in c and not (f == fp and name == 'fp_keep_new'):
                errors.append(f'{f}: {name} calls watched_fp_keep_new')
            if re.search(r'\bwatched_lower\(', c):
                errors.append(f'{f}: {name} calls watched_lower')
            if name in ('fp_keep_new', 'watched_fp_keep', 'watched_fp_kept', 'fp_keep_node') and \
                    'watched_new_borrow_hint(' in c:
                errors.append(f'{f}: {name} makes a new borrow of its own')
    # 5. the end check
    b = body_of(fp, 'watched_fp_keep_check')
    for e, what in [
        (r'let tag = f\.pk_tag\[k\];', 'the kept tag'),
        (r'if \(tag == watched_m::WATCHED_UNKNOWN_TAG\) \| \(tag == watched_m::WATCHED_EXPOSED_TAG\) \| wild \{ super::unsupported\(', 'the undecided unknown tag'),
        (r'let m = f\.m1\.chosen;', 'the snapshot\'s slots'),
        (r'let src = f\.pk_src\[k\];', 'the source\'s tag'),
        (r'let keeps = \(kind == FP_KEEP_MUT\) \| \(kind == FP_KEEP_SHR\);', 'the new borrows'),
        (r'let ok = if keeps \{ let \(passes, cell_below_w, below_w\) = watched_m::watched_fp_keep_verdict\( ?s, m, tag, src, f\.pk_cell & bit != 0, f\.pk_node\[k\],? ?\); if cell_below_w \{ super::unsupported\(', 'the verdict and its Cell case'),
        (r'if below_w \{ f\.pk_below_w = (?:f\.pk_below_w\.saturating_add\(1\)|core::intrinsics::saturating_add\(f\.pk_below_w, 1\)); \} passes \} else \{', 'the count and the result'),
        (r'f\.pk_ok = f\.pk_ok & ok;', 'pk_ok'),
    ]:
        if not re.search(e, b):
            errors.append(f'{fp}: watched_fp_keep_check lacks {what}')
    if b.count('watched_fp_keep_verdict(') != 1:
        errors.append(f'{fp}: watched_fp_keep_check calls watched_fp_keep_verdict more than once')
    for f in glue:
        for name, body in fns[f]:
            if 'watched_fp_keep_verdict(' in code(body) and not (f == fp and name == 'watched_fp_keep_check'):
                errors.append(f'{f}: {name} calls watched_fp_keep_verdict')
    for e in errors:
        print('error:', e)
    print('check_keep_sites:', 'ok' if not errors else f'{len(errors)} errors')
    return 1 if errors else 0

if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
