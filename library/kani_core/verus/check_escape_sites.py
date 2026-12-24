#!/usr/bin/env python3
"""Check, on the source, the sites of the ungated mode's escape bit (the script-based test
`aliasing_escape_sites` runs this).

usage: check_escape_sites.py <kani repository root>

The stub theorem's covered placement needs: every location that holds a pointer into the tracked
object at a stub's call holds the program's initial data, or the gate fails closed. The bit
records the other case: a pointer into the tracked object written to memory since the harness
started. What a proof cannot see is that every such write reaches the bit; this script checks it
on the source:
  1. Memory: a local is memory where its address is taken anywhere in its function (a `Ref` or
     `AddressOf` of it without a dereference), or it is passed in place to a call that another
     place may share; it leaves memory only where specifications alone take its address.
  2. Stores: `store_tags`, which every store of a value in memory reaches (an assignment to
     memory, the arguments of a function whose address is taken, a call's destination in
     memory, a drop of a local), calls `escape_actions` on the value before it looks at the
     tags, so every pointer of the value counts, whatever its tag. A call's destination in memory
     always reaches `store_tags`. Every `Action::StoreTag` is made in `store_tags`, or at the
     capture of a loop's pointers, which emits `Action::FpEscape` for the same place first.
  3. `escape_actions` emits `Action::FpEscape` for every pointer path of the value, the escape
     bit itself (`Action::FpEscapeUnknown`) for a path it cannot place, and for a value whose
     paths are incomplete, a union's bytes among them (`escape_paths_complete` is
     `prov_complete` without unions); it returns early only outside the ungated mode.
  4. Unions: an assignment calls `union_escapes`, which escapes the operands of a union's
     aggregate and the value that a transmute converts into a type whose paths are incomplete
     (before the assignment), and the value written through a union's field (after it).
  5. Intrinsics: the value that `atomic_store`, `atomic_xchg` (argument 1), `atomic_cxchg`
     (argument 2), `volatile_store`, `unaligned_volatile_store` and `nontemporal_store`
     (argument 1) write is escaped (`escape_operand`).
  6. Lowering: `Action::FpEscape` calls `WatchedFpEscape` with its guard and the place's address;
     `Action::FpEscapeUnknown` calls `WatchedFpEscapeUnknown`; `Action::FpEscapeAtCall` calls
     `WatchedFpEscapeAtCall`.
  7. The library: `watched_fp_escape` sets `WATCHED_FP_ESCAPED` where the stored pointer's object
     is the tracked object, unless it is the null object (0, which is no allocation),
     `watched_fp_escape_unknown` sets it, `watched_fp_escape_idata` sets
     it (10), and only `watched_fp_init` clears it (at the harness's start).
     `watched_fp_escape_at_call` copies it to `WATCHED_FP_ESCAPED_AT_CALL`, which only
     `watched_fp_init` clears otherwise. Both statics are excluded from `--nondet-static`
     (`KaniAliasingWatchedState`). `watched_fp_gate_escape_ok` fails where the copy is set,
     outside specification mode, whether or not a pointer of the call points into the tracked
     object (the function may load a stored pointer through memory its arguments reach).
  8. The compiler emits the check of the escape bit, with its own message, after the check of
     globals, wherever the gate may pass (`if ungated`).
  9. The call: a function that a footprint stub replaces copies the bit first at its entry, in
     the ungated mode (`Action::FpEscapeAtCall`, made nowhere else), before its entry stores and
     before its contract's closures capture its arguments; the stub's start is the first
     statement of the replace closure, and the gate checks the copy. The replace closure returns
     with `Action::FpEscapeRestore` (made nowhere else): the bit becomes the copy, or set where a
     pointer into the tracked object was kept since (`WATCHED_FP_ESCAPED_KEPT`): stored other
     than in a local of the storing function (`frame`, computed in `store_tags` only, from the
     store's place, and false for every other escape), converted into a union value, kept by a
     keep (`watched_fp_escape_keep`), or copied without its type once the bit is set (rule 10,
     which may move a pointer out of a local). What it forgets was stored in the locals of
     frames newer than the call, which a stub alone runs, and which end with it; the frames of
     the replaced function and of its contract's closures and helpers store the call's own
     arguments: before the mode's match, the replaced function only defines its markers and
     reads its mode, and its replacement arm only makes the closure and calls it.
 10. Initial data: a copy that keeps the bytes of a value, pointers included, from a global's
     initial data makes a location that holds a pointer and is not initial data. The sources
     of the copy intrinsics (`copy`, `copy_nonoverlapping` as a call and as MIR's statement,
     `volatile_copy_memory`,
     `volatile_copy_nonoverlapping_memory`, both sides of `typed_swap_nonoverlapping`,
     `volatile_load`, `unaligned_volatile_load`, the C library's `memcpy` and `memmove`), and
     every operand read behind a pointer of a value that may hold a union (`read_operand`;
     `may_hold_union`, true for every type whose fields it cannot list), reach
     `Action::FpEscapeIdata` or
     `Action::FpEscapeIdataPlace`, lowered to `WatchedFpEscapeIdata` on the source's address.
     `watched_fp_escape_idata` sets the bit where the source is in a global whose initial data
     points into the tracked object (`idata_points_into`), whose answer lists every pointer of
     every global's initial data (`codegen_alloc_in_memory` records them;
     `codegen_idata_points_into_fn` tests each).
 11. Integer words: a store of a value reads each integer of a pointer's size or more that it
     holds (`int_word_paths`, `is_int_word`) as a pointer, whose bits can name the tracked
     object (an address computed from a pointer), and counts a value whose integers the walk
     cannot list as unknown.
 12. Read-modify-writes of atomics (`is_atomic_rmw`: every atomic but loads, stores, exchanges,
     compare-exchanges and fences): after one, a pointer's place counts as an unknown store and
     an integer word's place is read as a pointer (`escape_rmw`).
Other memory-to-memory copies need no site: a typed copy of a pointer stores it (2), and any
other pointer in memory got there by a store (2, 4, 5, 11, 12) or a copy (10) that set the bit.
Exit status 0 when every check holds."""
import hashlib, os, re, sys

# The digests of the escape walk's internals (rules 17 and 18), of `code(body).strip()`.
ESCAPE_DIGESTS = {
    'int_word_walk': 'de271c5e41db1258c16f03d78aed468910c8bb846e79f1c79bc25a2fc015bab8',
    'may_hold_int_word': 'b6942ea88817c55b4e604c43bcba1a3dead09f302bb1130f5ea132d4ea24d1cd',
    'escape_rmw': '197565592cee21c0333d3ef18879edb52157e1fd82e91660044c0e3a4c04b65b',
}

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

def main(root):
    errors = []
    read = lambda p: open(os.path.join(root, p)).read()
    ca_text = read('kani-compiler/src/kani_middle/transform/check_aliasing.rs')
    fp_text = read('library/kani_core/src/aliasing_footprint.rs')
    ca_fns = functions(ca_text)
    fp_fns = functions(fp_text)

    def body_of(fns, name, where, nth=None):
        found = [code(b) for n, b in fns if n == name]
        if not found:
            errors.append(f'{where}: no function {name}')
            return ''
        return found[0] if nth is None else found[nth]

    # 1. memory
    new = body_of(ca_fns, 'new', 'check_aliasing.rs')
    if not re.search(r'if let StatementKind::Assign\( _, Rvalue::Ref\(_, _, place\) \| '
                     r'Rvalue::AddressOf\(_, place\), \) = &stmt\.kind && !place\.projection\.iter\(\)'
                     r'\.any\(\|elem\| matches!\(elem, ProjectionElem::Deref\)\) \{ '
                     r'address_taken\.insert\(place\.local\); \}', new) or \
            'in_memory: address_taken.clone(),' not in new:
        errors.append('check_aliasing.rs: memory is not every local whose address is taken')
    removals = [n for n, b in ca_fns if 'self.in_memory.remove(' in code(b)]
    if removals != ['note_spec_addresses'] and len(removals) != 1:
        errors.append(f'check_aliasing.rs: locals leave memory in {removals}')
    for n, b in ca_fns:
        c = code(b)
        if 'self.in_memory.remove(' in c and not re.search(
                r'for local in spec\.difference\(&program\) \{ self\.address_taken\.remove\(local\); '
                r'self\.in_memory\.remove\(local\); \}', c):
            errors.append(f'check_aliasing.rs: {n} removes a local from memory other than where '
                          'only specifications take its address')
    # 2. stores
    st = body_of(ca_fns, 'store_tags', 'check_aliasing.rs')
    sts = body_of(ca_fns, 'store_tags_seen', 'check_aliasing.rs')
    if st != '{ self.store_tags_seen(place, ty, tags, false, after) }' or not re.match(
            r'\{ after\.push\(Action::ClearTags \{ place: place\.clone\(\) \}\); let frame = '
            r'!place\.projection\.iter\(\)\.any\(\|elem\| matches!\(elem, ProjectionElem::Deref\)\); '
            r'if !seen \{ self\.escape_actions\(place, ty, frame, after\); \} '
            r'for \(suffix, tag\) in tags \{', sts):
        errors.append('check_aliasing.rs: store_tags does not escape the value before its tags')
    # A store skips its escape only where the walk saw the value before (`escape_seen`): a
    # union's aggregate, whose operand `union_escapes` escapes, or a constant without a pointer.
    seen_calls = re.findall(r'self\.store_tags_seen\(([^;(){}]*)\)', code(ca_text))
    if sorted(seen_calls) != sorted(['place, ty, tags, false, after',
                                     'lhs, lhs_ty, tags, seen, &mut after']) or \
            code(ca_text).count('let seen = self.escape_seen(rvalue); '
                                'self.store_tags_seen(lhs, lhs_ty, tags, seen, &mut after);') != 1:
        errors.append('check_aliasing.rs: a store skips its escape other than after escape_seen')
    seen = body_of(ca_fns, 'escape_seen', 'check_aliasing.rs')
    if not seen.startswith(
            '{ match rvalue { Rvalue::Aggregate(AggregateKind::Adt(def, ..), _) => def.kind() == '
            'AdtKind::Union, Rvalue::Use(Operand::Constant(constant), _) | '
            'Rvalue::Repeat(Operand::Constant(constant), _) => !self.const_may_carry(constant), '
            'Rvalue::Aggregate(..) |') or not seen.endswith('| Rvalue::Reborrow(..) => false, } }') \
            or seen.count('=> true') or seen.count('_ =>'):
        errors.append('check_aliasing.rs: escape_seen counts a value as seen other than a union\'s '
                      'aggregate or a constant without a pointer')
    # The constructions of `Action::StoreTag` (not the patterns that match it): each in
    # `store_tags`, at the capture of a loop's pointers, or at a footprint's keep, the latter two
    # after an `Action::FpEscape` of the same place.
    escaped_first = [
        r'if self\.pass\.footprints_ungated \{ let meta = place\.ty\(&self\.locals\)\.is_ok_and\(\|leaf\| '
        r'self\.is_dyn_wide\(leaf\)\); registers\.push\(Action::FpEscape \{ place: place\.clone\(\), '
        r'guard: guard\.clone\(\), frame: false, meta, \}\); \} registers\.push\(Action::StoreTag '
        r'\{ place, tag: TagValue::Local\(\*tag_local\), guard, outlives_frame: false, \}\);',
        r'if self\.pass\.footprints_ungated \{ self\.insert\( body, Action::FpEscapeKeep \{ place: '
        r'ptr\.clone\(\) \}, source, position, \); \} self\.insert\( body, '
        r'Action::StoreTag \{ place: ptr, tag: TagValue::Local\(tag\), guard: vec!\[\], '
        r'outlives_frame: true, \},',
    ]
    whole = code(ca_text)
    constructions = []
    for m in re.finditer(r'Action::StoreTag \{', whole):
        depth, j = 0, m.end() - 1
        while j < len(whole):
            if whole[j] == '{':
                depth += 1
            elif whole[j] == '}':
                depth -= 1
                if depth == 0:
                    break
            j += 1
        if not whole[j + 1:].lstrip().startswith('=>'):
            constructions.append(m.start())
    covered = 0
    for e in escaped_first:
        if not re.search(e, whole):
            errors.append(f'check_aliasing.rs: no StoreTag after its escape: {e[:60]}')
        else:
            covered += 1
    in_store_tags = whole.count('after.push(Action::StoreTag { place: ptr, tag, guard, outlives_frame });')
    if len(constructions) != covered + in_store_tags or in_store_tags != 1:
        errors.append(f'check_aliasing.rs: {len(constructions)} StoreTag constructions, '
                      f'{covered} after their escape and {in_store_tags} in store_tags')
    if not re.search(r'let dest_in_memory = self\.is_memory\(destination\) && '
                     r'self\.is_sized\(dest_ty\);', code(ca_text)) or \
            not re.search(r'if dest_in_memory \{ self\.store_tags\(destination, dest_ty, ret_tags, '
                          r'&mut after\); \}', code(ca_text)):
        errors.append('check_aliasing.rs: a call\'s destination in memory does not reach store_tags')
    # 3. escape_actions
    ea = body_of(ca_fns, 'escape_actions', 'check_aliasing.rs')
    if not ea.startswith('{ if !self.pass.footprints_ungated { return; } for suffix in self.prov_paths(ty) '
              '{ if let Some((ptr, guard)) = self.path_place_from(place, ty, &suffix) '
              '{ let meta = ptr.ty(&self.locals).is_ok_and(|leaf| self.is_dyn_wide(leaf)); '
              'out.push(Action::FpEscape { place: ptr, guard, frame, meta }); } else '
              '{ out.push(Action::FpEscapeUnknown { frame }); } } if !self.escape_paths_complete(ty) '
              '{ out.push(Action::FpEscapeUnknown { frame }); } let (words, complete) ='):
        errors.append(f'check_aliasing.rs: escape_actions is {ea!r}')
    calls = re.findall(r'self\.escape_actions\(([^;)]*)\)', code(ca_text))
    if sorted(calls) != sorted(['place, ty, frame, after', 'place, ty, false, out',
                                'lhs, lhs_ty, false, after', '&place, pointee, false, out']):
        errors.append(f'check_aliasing.rs: escape_actions is called as {calls}')
    eo = body_of(ca_fns, 'escape_operand', 'check_aliasing.rs')
    if eo != ('{ match operand { Operand::Copy(place) | Operand::Move(place) => match '
              'place.ty(body.locals()) { Ok(ty) => self.escape_actions(place, ty, false, out), '
              'Err(_) => out.push(Action::FpEscapeUnknown { frame: false }), }, '
              'Operand::Constant(constant) => { if self.pass.footprints_ungated && '
              'self.const_may_carry(constant) { out.push(Action::FpEscapeUnknown { frame: false }); '
              '} } Operand::RuntimeChecks(_) => {} } }'):
        errors.append(f'check_aliasing.rs: escape_operand does not escape every operand: {eo!r}')
    # 4. unions
    if code(ca_text).count('self.union_escapes(body, lhs, lhs_ty, rvalue, &mut actions, &mut after);') != 1:
        errors.append('check_aliasing.rs: the assignment does not call union_escapes once')
    ue = body_of(ca_fns, 'union_escapes', 'check_aliasing.rs')
    for e, what in [
        (r'Rvalue::Aggregate\(AggregateKind::Adt\(def, \.\.\), operands\) if def\.kind\(\) == '
         r'AdtKind::Union => \{ for operand in operands \{ self\.escape_operand\(body, operand, '
         r'before\); \} \}', 'the operands of a union aggregate'),
        (r'Rvalue::Cast\(CastKind::Transmute \| CastKind::BoxDerefTransmute, operand, target\) if '
         r'!self\.prov_complete\(\*target, false\) => \{ self\.escape_operand\(body, operand, '
         r'before\); \}', 'a transmute into a type with incomplete paths'),
        (r'if through_union_field\(body, lhs\) \{ self\.escape_actions\(lhs, lhs_ty, false, after\); \}',
         'a write through a union field'),
    ]:
        if not re.search(e, ue):
            errors.append(f'check_aliasing.rs: union_escapes does not escape {what}')
    # 5. intrinsics
    ia = body_of(ca_fns, 'intrinsic_accesses', 'check_aliasing.rs')
    if not re.search(r'let value = if name\.starts_with\("atomic_store"\) \|\| '
                     r'name\.starts_with\("atomic_xchg"\) \{ args\.get\(1\) \} else if '
                     r'name\.starts_with\("atomic_cxchg"\) \{ args\.get\(2\) \} else if matches!\( ?'
                     r'name, "volatile_store" \| "unaligned_volatile_store" \| "nontemporal_store",? ?\) '
                     r'\{ args\.get\(1\) \} else \{ None \}; if let Some\(value\) = value \{ '
                     r'self\.escape_operand\(body, value, actions\); \}', ia):
        errors.append('check_aliasing.rs: the storing intrinsics do not escape their value')
    # 6. lowering
    ins = body_of(ca_fns, 'insert', 'check_aliasing.rs')
    if not re.search(r'Action::FpEscape \{ place, guard, frame, meta \} => \{ let enabled = '
                     r'self\.guard_operand\(body, &guard, source, position\); let slot = '
                     r'self\.byte_address\(body, place, source, position\); let model = '
                     r'self\.model\(KaniModel::WatchedFpEscape, vec!\[\]\); let ret = '
                     r'unit_place\(body, span\); let args = vec!\[enabled, slot, '
                     r'bool_operand\(frame, span\), bool_operand\(meta, span\)\]; '
                     r'body\.insert_call\(&model, source, position, args, ret\); \}', ins) or \
            not re.search(r'Action::FpEscapeUnknown \{ frame \} => \{ let model = self\.model\('
                          r'KaniModel::WatchedFpEscapeUnknown, vec!\[\]\); let ret = '
                          r'unit_place\(body, span\); body\.insert_call\(&model, source, position, '
                          r'vec!\[bool_operand\(frame, span\)\], ret\); \}', ins) or \
            not re.search(r'Action::FpEscapeAtCall => \{ let model = self\.model\('
                          r'KaniModel::WatchedFpEscapeAtCall, vec!\[\]\); let ret = '
                          r'unit_place\(body, span\); body\.insert_call\(&model, source, '
                          r'position, vec!\[\], ret\); \}', ins):
        errors.append('check_aliasing.rs: the escape actions are not lowered to their models')
    # 7. the library
    esc = body_of(fp_fns, 'watched_fp_escape', 'aliasing_footprint.rs')
    if not re.search(r'if !enabled \|\| unsafe \{ WATCHED_FP_X_INERT \} \{ return; \} let ptr = unsafe '
                     r'\{ \*\(slot as \*const \*const u8\) \}; let obj = super::mem::pointer_object\(ptr\); '
                     r'if \(obj == wfp_m!\(\)\.tracked_object_id\) & \(obj != 0\) \{ '
                     r'watched_fp_escaped_set\(frame\); \} if meta \{ let '
                     r'meta = unsafe \{ \*\(slot as \*const \*const u8\)\.wrapping_add\(1\) \}; if '
                     r'super::mem::pointer_object\(meta\) == wfp_m!\(\)\.tracked_object_id \{ '
                     r'watched_fp_escaped_set\(frame\); \} \}', esc):
        errors.append('aliasing_footprint.rs: watched_fp_escape does not set the bit for the '
                      'tracked object')
    if 'watched_fp_escaped_set(frame);' not in body_of(fp_fns, 'watched_fp_escape_unknown',
                                                       'aliasing_footprint.rs'):
        errors.append('aliasing_footprint.rs: watched_fp_escape_unknown does not set the bit')
    writers = sorted(n for n, b in fp_fns if 'WATCHED_FP_ESCAPED =' in code(b))
    if writers != ['watched_fp_escape_keep', 'watched_fp_escape_restore', 'watched_fp_escaped_set',
                   'watched_fp_init']:
        errors.append(f'aliasing_footprint.rs: the bit is written by {writers}')
    setter = body_of(fp_fns, 'watched_fp_escaped_set', 'aliasing_footprint.rs')
    if setter != ('{ unsafe { WATCHED_FP_ESCAPED = true }; if !frame '
                  '{ unsafe { WATCHED_FP_ESCAPED_KEPT = true }; } }'):
        errors.append(f'aliasing_footprint.rs: watched_fp_escaped_set is {setter!r}')
    callers = sorted(n for n, b in fp_fns if 'watched_fp_escaped_set(' in code(b)
                     and n != 'watched_fp_escaped_set')
    if callers != ['watched_fp_escape', 'watched_fp_escape_idata', 'watched_fp_escape_unknown']:
        errors.append(f'aliasing_footprint.rs: the bit is set by {callers}')
    keep = body_of(fp_fns, 'watched_fp_escape_keep', 'aliasing_footprint.rs')
    if not re.search(r'let ptr = unsafe \{ \*\(slot as \*const \*const u8\) \}; if '
                     r'super::mem::pointer_object\(ptr\) == wfp_m!\(\)\.tracked_object_id \{ unsafe \{ '
                     r'WATCHED_FP_ESCAPED = true \}; unsafe \{ WATCHED_FP_ESCAPED_KEPT = true \}; \}', keep):
        errors.append(f'aliasing_footprint.rs: watched_fp_escape_keep is {keep!r}')
    kept_writers = sorted(n for n, b in fp_fns if 'WATCHED_FP_ESCAPED_KEPT =' in code(b))
    if kept_writers != ['watched_fp_escape_idata', 'watched_fp_escape_keep',
                        'watched_fp_escape_restore', 'watched_fp_escaped_set', 'watched_fp_init']:
        errors.append(f'aliasing_footprint.rs: the kept bit is written by {kept_writers}')
    if 'unsafe { WATCHED_FP_ESCAPED_KEPT = false };' not in body_of(fp_fns, 'watched_fp_init',
                                                                    'aliasing_footprint.rs') or \
            not re.search(r'#\[kanitool::fn_marker = "KaniAliasingWatchedState"\]\s*'
                          r'static mut WATCHED_FP_ESCAPED_KEPT: bool = false;', fp_text):
        errors.append('aliasing_footprint.rs: the kept bit is not cleared at init or is havocked')
    if not re.search(r'Action::FpEscapeKeep \{ place \} => \{ let slot = self\.byte_address\(body, '
                     r'place, source, position\); let model = self\.model\(KaniModel::WatchedFpEscapeKeep, '
                     r'vec!\[\]\); let ret = unit_place\(body, span\); body\.insert_call\(&model, source, '
                     r'position, vec!\[slot\], ret\); \}', ins) or \
            code(ca_text).count('Action::FpEscapeKeep') != 2:
        errors.append('check_aliasing.rs: the escape of a keep is not lowered to its model, or is '
                      'made elsewhere')
    if 'unsafe { WATCHED_FP_ESCAPED = false };' not in body_of(fp_fns, 'watched_fp_init',
                                                              'aliasing_footprint.rs'):
        errors.append('aliasing_footprint.rs: watched_fp_init does not clear the bit')
    if not re.search(r'#\[kanitool::fn_marker = "KaniAliasingWatchedState"\]\s*'
                     r'static mut WATCHED_FP_ESCAPED: bool = false;', fp_text):
        errors.append('aliasing_footprint.rs: the bit is not excluded from --nondet-static')
    at_call = body_of(fp_fns, 'watched_fp_escape_at_call', 'aliasing_footprint.rs')
    if at_call != '{ unsafe { WATCHED_FP_ESCAPED_AT_CALL = WATCHED_FP_ESCAPED }; }':
        errors.append(f'aliasing_footprint.rs: watched_fp_escape_at_call is {at_call!r}')
    copy_writers = sorted(n for n, b in fp_fns if 'WATCHED_FP_ESCAPED_AT_CALL =' in code(b))
    if copy_writers != ['watched_fp_escape_at_call', 'watched_fp_init']:
        errors.append(f'aliasing_footprint.rs: the copy of the bit is written by {copy_writers}')
    if 'unsafe { WATCHED_FP_ESCAPED_AT_CALL = false };' not in body_of(
            fp_fns, 'watched_fp_init', 'aliasing_footprint.rs'):
        errors.append('aliasing_footprint.rs: watched_fp_init does not clear the copy of the bit')
    if not re.search(r'#\[kanitool::fn_marker = "KaniAliasingWatchedState"\]\s*'
                     r'static mut WATCHED_FP_ESCAPED_AT_CALL: bool = false;', fp_text):
        errors.append('aliasing_footprint.rs: the copy of the bit is not excluded from '
                      '--nondet-static')
    gate = body_of(fp_fns, 'watched_fp_gate_escape_ok', 'aliasing_footprint.rs')
    if gate != '{ (wfp_calls!(spec) != 0) || !unsafe { WATCHED_FP_ESCAPED_AT_CALL } }':
        errors.append(f'aliasing_footprint.rs: watched_fp_gate_escape_ok is {gate!r}')
    # 8. the compiler's check
    c = code(ca_text)
    if not re.search(r'Some\(global_ok\), MSG_FP_GATE_GLOBAL, \); let escape_ok = '
                     r'body\.new_local\(Ty::bool_ty\(\), span, Mutability::Not\); let model = '
                     r'self\.model\(KaniModel::WatchedFpGateEscapeOk, vec!\[\]\); '
                     r'body\.insert_call\( &model, source, position, vec!\[\], '
                     r'Place::from\(escape_ok\), \); body\.insert_check\( '
                     r'&self\.pass\.footprint_gate, source, position, Some\(escape_ok\), '
                     r'MSG_FP_GATE_ESCAPED, \);', c):
        errors.append('check_aliasing.rs: the check of the escape bit does not follow the check '
                      'of globals')
    if c.count('KaniModel::WatchedFpGateEscapeOk') != 1:
        errors.append('check_aliasing.rs: the check of the escape bit is emitted more than once')
    # 9. the call
    if not re.search(r'let mut source = SourceInstruction::Terminator \{ bb: 0 \}; '
                     r'if self\.fp\.stub_args\.is_some\(\) && self\.pass\.footprints_ungated \{ '
                     r'self\.insert\(body, Action::FpEscapeAtCall, &mut source, '
                     r'InsertPosition::Before\); \}', c):
        errors.append('check_aliasing.rs: a function that a footprint stub replaces does not copy '
                      'the escape bit first at its entry')
    if c.count('Action::FpEscapeAtCall') != 2 or c.count('KaniModel::WatchedFpEscapeAtCall') != 1:
        errors.append('check_aliasing.rs: the copy of the escape bit is made other than at the '
                      'entry of a function that a footprint stub replaces')
    # 10. initial data
    ia = body_of(ca_fns, 'intrinsic_accesses', 'check_aliasing.rs')
    for e, what in [
        (r'"copy" \| "copy_nonoverlapping" => \{ [^}]*self\.escape_idata\(&args\[0\], actions\); \}',
         'copy and copy_nonoverlapping'),
        (r'"volatile_copy_memory" \| "volatile_copy_nonoverlapping_memory" => \{ [^}]*'
         r'self\.escape_idata\(&args\[1\], actions\); \}', 'the volatile copies'),
        (r'"typed_swap_nonoverlapping" => \{ [^}]*self\.escape_idata\(&args\[0\], actions\); '
         r'self\.escape_idata\(&args\[1\], actions\); \}', 'typed_swap_nonoverlapping'),
        (r'"volatile_load" \| "unaligned_volatile_load" => \{ [^}]*'
         r'self\.escape_idata\(&args\[0\], actions\); \}', 'the volatile loads'),
    ]:
        if not re.search(e, ia):
            errors.append(f'check_aliasing.rs: the source of {what} does not reach escape_idata')
    if not re.search(r'StatementKind::Intrinsic\(NonDivergingIntrinsic::CopyNonOverlapping\(copy\)\) '
                     r'=> \{ [^}]*\} self\.access_count\(body, &copy\.src, Some\(&copy\.count\), false, '
                     r'&mut actions\); self\.access_count\(body, &copy\.dst, Some\(&copy\.count\), true, '
                     r'&mut actions\); self\.escape_idata\(&copy\.src, &mut actions\);', code(ca_text)):
        errors.append('check_aliasing.rs: the source of the copy_nonoverlapping statement does not '
                      'reach escape_idata')
    fa = body_of(ca_fns, 'foreign_accesses', 'check_aliasing.rs')
    if not re.search(r'\("memcpy" \| "memmove", \[dst, src, count\]\) => \{ [^}]*'
                     r'self\.escape_idata\(src, before\); \}', fa):
        errors.append('check_aliasing.rs: the source of memcpy and memmove does not reach '
                      'escape_idata')
    ei = body_of(ca_fns, 'escape_idata', 'check_aliasing.rs')
    if ei != ('{ if self.pass.footprints_ungated { actions.push(Action::FpEscapeIdata '
              '{ ptr: ptr.clone() }); } }'):
        errors.append(f'check_aliasing.rs: escape_idata is {ei!r}')
    rd = body_of(ca_fns, 'read_operand', 'check_aliasing.rs')
    if not re.search(r'if self\.pass\.footprints_ungated && place\.projection\.iter\(\)\.any\('
                     r'\|elem\| matches!\(elem, ProjectionElem::Deref\)\) && '
                     r'place ?\.ty\(body\.locals\(\)\) ?\.is_ok_and\(\|ty\| self\.may_hold_union\('
                     r'ty, MAX_RETAG_SEARCH_DEPTH\)\) \{ actions\.push\(Action::FpEscapeIdataPlace '
                     r'\{ place: place\.clone\(\) \}\); \}', rd):
        errors.append('check_aliasing.rs: an operand read behind a pointer of a value that may '
                      'hold a union does not reach the escape bit')
    reads = [n for n, b in ca_fns if re.search(r'Action::Access \{ place: [^}]*is_write: false',
                                                code(b))]
    # The in-place protections read an argument that the call's operands read too.
    if reads != ['read', 'in_place_protections']:
        errors.append(f'check_aliasing.rs: place reads are recorded outside read: {reads}')
    # Every copy of a value from a place goes through `read_operand`: the other callers of `read`
    # are the loads of `eval_place` (pointers), reborrows and drops (no copy), and the bitwise
    # copies of `Reborrow` and `CopyForDeref` (pointers).
    callers = sorted(n for n, b in ca_fns if 'self.read(body,' in code(b))
    if callers != ['eval_place', 'read_operand', 'reborrow', 'statement_actions',
                   'terminator_actions']:
        errors.append(f'check_aliasing.rs: read is called from {callers}')
    mu = body_of(ca_fns, 'may_hold_union', 'check_aliasing.rs')
    if not re.search(r'K::Adt\(def, _\) if def\.is_union\(\) => return true,', mu) or \
            not re.search(r'_ => return true, \}; if fields\.is_empty\(\) \{ return false; \} '
                          r'depth == 0 \|\| fields', mu):
        errors.append('check_aliasing.rs: may_hold_union is not conservative')
    if not re.search(r'Action::FpEscapeIdata \{ ptr \} => \{ let src = self\.raw_ptr_operand\('
                     r'body, ptr, Ty::unsigned_ty\(UintTy::U8\), source, position\); let model = '
                     r'self\.model\(KaniModel::WatchedFpEscapeIdata, vec!\[\]\); let ret = '
                     r'unit_place\(body, span\); body\.insert_call\(&model, source, position, '
                     r'vec!\[src\], ret\); \}', ins) or \
            not re.search(r'Action::FpEscapeIdataPlace \{ place \} => \{ let src = '
                          r'self\.byte_address\(body, place, source, position\); let model = '
                          r'self\.model\(KaniModel::WatchedFpEscapeIdata, vec!\[\]\); let ret = '
                          r'unit_place\(body, span\); body\.insert_call\(&model, source, '
                          r'position, vec!\[src\], ret\); \}', ins):
        errors.append('check_aliasing.rs: the escape actions of initial data are not lowered to '
                      'their model')
    eid = body_of(fp_fns, 'watched_fp_escape_idata', 'aliasing_footprint.rs')
    if not re.search(r'if super::mem::idata_points_into\( super::mem::pointer_object\(src\), '
                     r'wfp_m!\(\)\.tracked_object_id, ?\) \{ watched_fp_escaped_set\(false\); \} '
                     r'if unsafe \{ WATCHED_FP_ESCAPED \} \{ unsafe \{ WATCHED_FP_ESCAPED_KEPT = true \}; \}',
                     eid):
        errors.append(f'aliasing_footprint.rs: watched_fp_escape_idata is {eid!r}')
    op = read('kani-compiler/src/codegen_cprover_gotoc/codegen/operand.rs')
    op_fns = functions(op)
    aim = body_of(op_fns, 'codegen_alloc_in_memory', 'operand.rs')
    if not re.search(r'let alloc_data = self\.codegen_allocation_data\(&alloc, loc\); let pointers: '
                     r'Vec<Expr> = alloc_data \.iter\(\) \.filter_map\(\|d\| match d \{ '
                     r'AllocData::Expr\(e\) => Some\(e\.clone\(\)\), AllocData::Bytes\(_\) => None, \}\) '
                     r'\.collect\(\); if !pointers\.is_empty\(\) \{ self\.idata_pointers\.entry\('
                     r'name\.as_str\(\)\.into\(\)\)\.or_insert\(pointers\); \}', aim):
        errors.append('operand.rs: codegen_alloc_in_memory does not record the pointers of its '
                      'initial data')
    hk = read('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs')
    gen = body_of(functions(hk), 'codegen_idata_points_into_fn', 'hooks.rs')
    if not re.search(r'let globals: Vec<\(InternedString, Type, Vec<Expr>\)> = self \.idata_pointers '
                     r'\.iter\(\)', gen) or 'pointers .into_iter() .map(|ptr|' not in gen or \
            'obj.clone().eq(object(ptr))' not in gen or 'src_obj.clone().eq(global)' not in gen:
        errors.append('hooks.rs: codegen_idata_points_into_fn does not test every pointer of every '
                      'recorded global')
    ci = code(read('kani-compiler/src/codegen_cprover_gotoc/compiler_interface.rs'))
    if 'gcx.codegen_global_object_fn(); gcx.codegen_idata_points_into_fn();' not in ci:
        errors.append('compiler_interface.rs: the answer of idata_points_into is not generated after '
                      'the codegen of the harness')
    restore = body_of(fp_fns, 'watched_fp_escape_restore', 'aliasing_footprint.rs')
    if restore != ('{ if unsafe { WATCHED_FP_HAVOC_BYTES } >= core::mem::size_of::<*const u8>() '
                   '{ unsafe { WATCHED_FP_ESCAPED_KEPT = true }; } unsafe { WATCHED_FP_ESCAPED = '
                   'WATCHED_FP_ESCAPED_AT_CALL || WATCHED_FP_ESCAPED_KEPT; } }'):
        errors.append(f'aliasing_footprint.rs: watched_fp_escape_restore is {restore!r}')
    if not re.search(r'TerminatorKind::Return => \{ if let Some\(depth\) = self\.spec_depth .{0,400}? '
                     r'if self\.stub_start && self\.pass\.footprints_ungated \{ '
                     r'before\.push\(Action::FpEscapeRestore\); \}', c):
        errors.append('check_aliasing.rs: the replace closure does not return with the restore of '
                      'the escape bit')
    if not re.search(r'let stub_start = fp\.stub\.is_some\(\) && holds_stub_start\(&body\);', c) or \
            'instrumenter.stub_start = stub_start;' not in c:
        errors.append('check_aliasing.rs: the restore of the escape bit is not where stubs start')
    if c.count('Action::FpEscapeRestore') != 2 or c.count('KaniModel::WatchedFpEscapeRestore') != 1:
        errors.append('check_aliasing.rs: the escape bit is restored elsewhere than at the stub\'s start')
    bs = code(read('library/kani_macros/src/sysroot/contracts/bootstrap.rs'))
    prefix = re.search(r'#vis #defaultness #sig \{(.*?)match kani_contract_mode \{', bs)
    if not prefix or re.sub(r'#\[[^\]]*\]|\bconst fn [a-z_]+(<[^{]*>)?\([^)]*\)( -> [^{]*)? \{[^}]*\}', '',
                                prefix.group(1)).split() != \
            ['#clause_markers', 'let', 'kani_contract_mode', '=', 'kani_contract_mode();']:
        errors.append('bootstrap.rs: the replaced function does more than define its markers and '
                      'read its mode before the mode\'s match')
    if 'kani::internal::REPLACE => { #replace_closure; kani_register_contract(#replace_ident) }' \
            not in bs:
        errors.append('bootstrap.rs: the replacement arm does more than make the closure and call it')
    ce = read('library/kani_macros/src/sysroot/clause_exits.rs')
    cm = body_of(functions(ce), 'clause_marker_fns', 'clause_exits.rs')
    if re.sub(r'#\[[^\]]*\]|\bconst fn [a-z_]+\([^)]*\) \{\}', '', cm).split() != ['{', 'quote!(', ')', '}']:
        errors.append(f'clause_exits.rs: the clause markers are more than functions: {cm!r}')

    # 11. the walk: every kind of type that may carry a pointer's provenance has a path, or makes
    # the walk incomplete. The walks list every kind (no catch-all arm, so a new kind fails to
    # compile), and only the kinds without provenance count as holding none.
    def catch_all(body):
        return re.findall(r'(?<![\w(])_ =>', code(body))
    for name in ['prov_walk', 'prov_complete_at', 'may_carry_provenance', 'escape_operand',
                 'const_may_carry', 'union_escapes']:
        b = body_of(ca_fns, name, 'check_aliasing.rs')
        if catch_all(b):
            errors.append(f'check_aliasing.rs: {name} has a catch-all arm')
    leaf = body_of(functions(ca_text), 'is_prov_leaf', 'check_aliasing.rs')
    if code(leaf) != '{ is_pointer(ty) || is_fn_ptr(ty) }':
        errors.append(f'check_aliasing.rs: is_prov_leaf is {leaf!r}')
    if code(body_of(ca_fns, 'is_pointer', 'check_aliasing.rs')) != \
            '{ let kind = ty.kind(); kind.is_ref() || kind.is_raw_ptr() }':
        errors.append('check_aliasing.rs: is_pointer is not every reference and raw pointer')
    if code(body_of(ca_fns, 'is_fn_ptr', 'check_aliasing.rs')) != \
            '{ matches!(ty.kind(), TyKind::RigidTy(RigidTy::FnPtr(_))) }':
        errors.append('check_aliasing.rs: is_fn_ptr is not every function pointer')
    mc = code(body_of(ca_fns, 'may_carry_provenance', 'check_aliasing.rs'))
    if mc.count('return false') != 3 or \
            'K::Bool | K::Char | K::Int(_) | K::Uint(_) | K::Float(_) | K::Str | K::Never => { ' \
            'return false; }' not in mc or 'K::FnDef(..) => return false,' not in mc or \
            'if fields.is_empty() { return false; }' not in mc or \
            'K::RawPtr(..) | K::Ref(..) | K::FnPtr(..) => return true,' not in mc or \
            not re.search(r'K::Adt\(def, _\) if def\.is_union\(\) => \{ return ty\.layout\(\)\.map_or\('
                          r'true, \|layout\| layout\.shape\(\)\.size\.bytes\(\) != 0\); \}', mc) or \
            not re.search(r'K::Foreign\(_\) \| K::Dynamic\(\.\.\) [^=]*=> return true, \};', mc):
        errors.append('check_aliasing.rs: may_carry_provenance counts a kind that may carry '
                      'provenance as holding none')
    pw = code(body_of(ca_fns, 'prov_walk', 'check_aliasing.rs'))
    if not pw.startswith('{ if out.len() >= max_paths || (depth == 0 && !is_prov_leaf(ty)) { return; } '
                         'if is_prov_leaf(ty) { out.push(prefix); return; }'):
        errors.append('check_aliasing.rs: prov_walk does not stop at every leaf')
    pc = code(body_of(ca_fns, 'prov_complete_at', 'check_aliasing.rs'))
    if not pc.startswith('{ if *count >= max_paths || (depth == 0 && !is_prov_leaf(ty)) { return '
                         '!self.may_carry_provenance(ty, MAX_RETAG_SEARCH_DEPTH); } if '
                         'is_prov_leaf(ty) { *count += 1; return true; }') or \
            'K::Adt(def, _) if def.is_union() => unions || !self.may_carry_provenance(ty, 1),' \
            not in pc or not re.search(r'\| K::Error\(_\) => !self\.may_carry_provenance\(ty, '
                                       r'MAX_RETAG_SEARCH_DEPTH\), \} \}$', pc):
        errors.append('check_aliasing.rs: prov_complete_at counts a value that may carry '
                      'provenance as listed')
    if code(body_of(ca_fns, 'escape_paths_complete', 'check_aliasing.rs')) != \
            '{ self.prov_complete(ty, false) }':
        errors.append('check_aliasing.rs: the escape walk is not the provenance walk, without '
                      'unions')
    # 12. operands: every kind of operand reaches the bit
    cm = code(body_of(ca_fns, 'const_may_carry', 'check_aliasing.rs'))
    if cm != ('{ self.may_carry_provenance(constant.const_.ty(), MAX_RETAG_SEARCH_DEPTH) && match '
              'constant.const_.kind() { ConstantKind::Allocated(alloc) => '
              '!alloc.provenance.ptrs.is_empty(), ConstantKind::ZeroSized => false, '
              'ConstantKind::Ty(_) | ConstantKind::Unevaluated(_) | ConstantKind::Param(_) => true, '
              '} }'):
        errors.append(f'check_aliasing.rs: const_may_carry is {cm!r}')
    ro = code(body_of(ca_fns, 'read_operand', 'check_aliasing.rs'))
    if not ro.startswith('{ if let Operand::Constant(constant) = operand && '
                         'self.pass.footprints_ungated && self.may_hold_union(constant.const_.ty(), '
                         'MAX_RETAG_SEARCH_DEPTH) && self.const_may_carry(constant) { '
                         'actions.push(Action::FpEscapeUnknown { frame: false }); }'):
        errors.append('check_aliasing.rs: a constant that may hold a union does not reach the bit')
    # 13. stub havocs: every write of a footprint stub's havoc counts toward the kept bit
    if not re.search(r'if self\.fp\.stub\.is_none\(\) \{ before\.push\(Action::Access \{ place: '
                     r'pointee, tag, is_write: true, guard: vec!\[\], \}\); \} else if '
                     r'self\.pass\.footprints_ungated \{ before\.push\(Action::FpHavoc \{ ptr: '
                     r'args\[0\]\.clone\(\) \}\); \}', code(ca_text)):
        errors.append('check_aliasing.rs: a stub\'s havoc does not reach Action::FpHavoc')
    if not re.search(r'KaniFunction::Intrinsic\(KaniIntrinsic::WriteAny\) \| KaniFunction::Model\( '
                     r'KaniModel::WriteAnySlim \| KaniModel::WriteAnyRaw \| KaniModel::WriteAnySlice '
                     r'\| KaniModel::WriteAnyStr \)\)', code(ca_text)):
        errors.append('check_aliasing.rs: the havoc site does not take every write_any')
    if not re.search(r'Action::FpHavoc \{ ptr \} => \{ [^}]*self\.model\(KaniModel::WatchedFpHavoc, '
                     r'vec!\[pointee\]\); [^}]*body\.insert_call\(&model, source, position, '
                     r'vec!\[ptr\], ret\); \}', ins):
        errors.append('check_aliasing.rs: Action::FpHavoc is not lowered to its model')
    hv = code(body_of(fp_fns, 'watched_fp_havoc', 'aliasing_footprint.rs'))
    if hv != ('{ if (wfp_calls!(spec) != 0) || unsafe { WATCHED_FP_X_INERT } { return; } if '
              '(wfp!().a_count > 0) || unsafe { WATCHED_FP_X_GLOBAL } { let size = match '
              'super::mem::checked_size_of_raw(ptr) { Some(size) => size, None => usize::MAX, }; '
              'unsafe { '
              'WATCHED_FP_HAVOC_BYTES = core::intrinsics::saturating_add(WATCHED_FP_HAVOC_BYTES, '
              'size) }; } }'):
        errors.append(f'aliasing_footprint.rs: watched_fp_havoc is {hv!r}')
    # 14. entry and drop stores: every argument in memory at the function's entry, and a local
    # whose drop glue gets its address, are stored with or without listed pointers
    # (`stores_value`, the one rule of the stores that run only where they have something to store)
    sv = body_of(ca_fns, 'stores_value', 'check_aliasing.rs')
    if sv != '{ !tags.is_empty() || (self.pass.footprints_ungated && self.is_sized(ty)) }':
        errors.append(f'check_aliasing.rs: stores_value is {sv!r}')
    if not re.search(r'let mut entry_tags: Vec<\(PathKey, Local\)> = entry_tags\.into_iter\(\)\.collect\(\); '
                     r'entry_tags\.sort\(\); for local in 1\.\.=body\.arg_count\(\) \{ let tags: Vec<_> = '
                     r'entry_tags', code(ca_text)):
        errors.append('check_aliasing.rs: the entry stores skip an argument')
    if not re.search(r'let ty = body\.locals\(\)\[local\]\.ty; let in_memory = !tags\.is_empty\(\) '
                     r'\|\| self\.in_memory\.contains\(&local\); if !\(in_memory && '
                     r'self\.stores_value\(ty, &tags\)\) \{ continue; \} let mut actions = vec!\[\]; '
                     r'self\.store_tags\(&Place::from\(local\), ty, tags, &mut actions\);', code(ca_text)):
        errors.append('check_aliasing.rs: an argument in memory without listed pointers is not '
                      'stored for the escape bit')
    if not re.search(r'if !self\.is_memory\(place\) && self\.is_sized\(ty\) \{ let tags: Vec<_> = self '
                     r'\.flat_paths\(ty\) \.into_iter\(\) \.map\(\|suffix\| \{ let tag = '
                     r'self\.place_ptr_tag\(place, &suffix\); \(suffix, tag\) \}\) \.collect\(\); if '
                     r'self\.stores_value\(ty, &tags\) \{ self\.store_tags\(place, ty, tags, &mut '
                     r'before\); \} \} before\.push\(Action::DropRetag \{', code(ca_text)):
        errors.append('check_aliasing.rs: a dropped local without listed pointers is not stored for '
                      'the escape bit')
    if code(ca_text).count('self.stores_value(') != 2:
        errors.append('check_aliasing.rs: stores_value has callers other than the entry and drop '
                      'stores')
    # 15. argument words: the placement check reads every word of an argument that FpArg does
    # not count, and fails closed where the walk is incomplete
    if not re.search(r'let word_paths = if self\.pass\.footprints_ungated \{ self\.prov_paths\(ty\) '
                     r'\} else \{ vec!\[\] \}; for path in word_paths \{', code(ca_text)) or \
            not re.search(r'let word = match leaf \{ Some\(leaf\) if is_fn_ptr\(leaf\) => Some\(0\), '
                          r'Some\(leaf\) if self\.is_dyn_wide\(leaf\) => Some\(1\), Some\(_\) => None, '
                          r'None => Some\(0\), \};', code(ca_text)) or \
            not re.search(r'if !self\.flat_paths_complete\(ty\) \|\| \(self\.pass\.footprints_ungated '
                          r'&& !self\.prov_complete\(ty, false\)\) \{', code(ca_text)):
        errors.append('check_aliasing.rs: the placement check does not read every word of the '
                      'arguments')
    aw = code(body_of(fp_fns, 'watched_fp_arg_word', 'aliasing_footprint.rs'))
    if aw != ('{ if !enabled || (wfp_calls!(spec) != 0) || unsafe { WATCHED_FP_X_INERT } { return; } '
              'let ptr = unsafe { *(slot as *const *const u8).wrapping_add(word) }; if '
              'super::mem::pointer_object(ptr) == wfp_m!().tracked_object_id { wfp!().a_unknown = '
              'true; } }'):
        errors.append(f'aliasing_footprint.rs: watched_fp_arg_word is {aw!r}')
    # 16. inert objects: functions and vtables, which no place accesses
    init = code(body_of(fp_fns, 'watched_fp_init', 'aliasing_footprint.rs'))
    if 'unsafe { WATCHED_FP_X_INERT = ungated && super::mem::is_inert_object(wfp_m!().tracked_object_id) };' \
            not in init or 'unsafe { WATCHED_FP_X_GLOBAL = ungated && super::mem::is_global_object(wfp_m!().tracked_object_id) };' \
            not in init:
        errors.append('aliasing_footprint.rs: watched_fp_init does not set the inert and global flags')
    inert_writers = sorted(n for n, b in fp_fns if 'WATCHED_FP_X_INERT =' in code(b))
    if inert_writers != ['watched_fp_init']:
        errors.append(f'aliasing_footprint.rs: the inert flag is written by {inert_writers}')
    hk2 = read('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs')
    gen2 = code(body_of(functions(hk2), 'codegen_inert_object_fn', 'hooks.rs'))
    if '((sym.typ.is_code() && !matches!(sym.value, SymbolValues::None)) || vtables.contains(*name))' \
            not in gen2:
        errors.append('hooks.rs: the inert objects are not every function and vtable')
    rv = code(read('kani-compiler/src/codegen_cprover_gotoc/codegen/rvalue.rs'))
    if 'let vtable_impl_name = format!("{vtable_name}_impl_for_{src_name}"); ' \
            'self.vtable_objects.insert(vtable_impl_name.as_str().into());' not in rv:
        errors.append('rvalue.rs: a vtable is not recorded as inert')
    if 'gcx.codegen_idata_points_into_fn(); gcx.codegen_inert_object_fn();' not in ci:
        errors.append('compiler_interface.rs: the inert objects are not generated after the harness')
    rp = read('library/kani_macros/src/sysroot/contracts/replace.rs')
    if not re.search(r'if let Some\(start\) = start \{\s*body\.block\.stmts\.insert\(0, start\);'
                     r'\s*\}\s*\}', rp):
        errors.append('replace.rs: the stub\'s start is not the first statement of the replace '
                      'closure')
    # 17. integer words in stored values
    ea = body_of(ca_fns, 'escape_actions', 'check_aliasing.rs')
    if not re.search(r'let \(words, complete\) = self\.int_word_paths\(ty\); for suffix in words \{ if let '
                     r'Some\(\(word, guard\)\) = self\.path_place_from\(place, ty, &suffix\) \{ let meta = '
                     r'word\.ty\(&self\.locals\)\.is_ok_and\(\|leaf\| \{ leaf\.layout\(\)\.is_ok_and\(\|layout\| '
                     r'layout\.shape\(\)\.size\.bytes\(\) > 8\) \}\); out\.push\(Action::FpEscape \{ place: word, '
                     r'guard, frame, meta \}\); \} else \{ out\.push\(Action::FpEscapeUnknown \{ frame \}\); \} \} '
                     r'if !complete \{ out\.push\(Action::FpEscapeUnknown \{ frame \}\); \}', ea):
        errors.append('check_aliasing.rs: a stored integer word is not read as a pointer, or an '
                      'incomplete walk of them is not unknown')
    iw = body_of(ca_fns, 'is_int_word', 'check_aliasing.rs').strip()
    if iw != ('{ matches!(ty.kind().rigid(), Some(RigidTy::Int(_) | RigidTy::Uint(_))) && '
              'ty.layout().is_ok_and(|layout| { layout.shape().size.bytes() >= '
              'MachineInfo::target().pointer_width.bytes() }) }'):
        errors.append(f'check_aliasing.rs: is_int_word is {iw!r}')
    iwalk = body_of(ca_fns, 'int_word_walk', 'check_aliasing.rs')
    if not all(t in iwalk for t in [
            'if is_int_word(ty) { if out.len() >= MAX_PATHS_PER_LOCAL { return false; } out.push(prefix); '
            'return true; }',
            'if len > MAX_PATHS_PER_LOCAL as u64 { return !self.may_hold_int_word(elem); }',
            '| K::Adt(..) => return true,',
            '| K::Error(_) => return false,',
            'if depth == 0 { return fields.iter().all(|(_, field_ty)| !self.may_hold_int_word(*field_ty)); }']) \
            or re.search(r'(^|[{,] )_ =>', iwalk):
        errors.append('check_aliasing.rs: int_word_walk skips an integer word, or counts a value it '
                      'cannot list as complete')
    # 18. read-modify-writes of atomics
    rmw = body_of(ca_fns, 'is_atomic_rmw', 'check_aliasing.rs').strip()
    if rmw != ('{ name.starts_with("atomic_") && !["atomic_load", "atomic_store", "atomic_xchg", '
               '"atomic_cxchg"] .iter() .any(|kind| name.starts_with(kind)) && !name.contains("fence") }'):
        errors.append(f'check_aliasing.rs: is_atomic_rmw is {rmw!r}')
    er = body_of(ca_fns, 'escape_rmw', 'check_aliasing.rs')
    if 'match (pointee, place) { (Some(pointee), Some(place)) if !is_prov_leaf(pointee) => { ' \
            'self.escape_actions(&place, pointee, false, out) } _ => out.push(Action::FpEscapeUnknown { ' \
            'frame: false }), }' not in er:
        errors.append('check_aliasing.rs: a read-modify-write of a pointer is not an unknown store')
    if 'name if is_atomic_rmw(name) => self.escape_rmw(body, &args[0], &mut after),' not in code(ca_text):
        errors.append('check_aliasing.rs: a read-modify-write of an atomic does not reach the escape '
                      'bit after the call')
    # 18: the match over the intrinsics a call calls, whole (no arm before the read-modify-write arm
    # may take one of its names).
    cac = code(ca_text)
    key = 'self.intrinsic_accesses(body, &name, args, &mut before); match name.as_str() {'
    at = cac.find(key)
    if at < 0 or cac.count(key) != 1:
        errors.append('check_aliasing.rs: no single match over the intrinsics at a call')
    else:
        start = at + len(key) - 1
        depth = 0
        for end in range(start, len(cac)):
            depth += {'{': 1, '}': -1}.get(cac[end], 0)
            if depth == 0:
                break
        if hashlib.sha256(cac[start:end + 1].encode()).hexdigest() != 'cf38c8624c6cca3a62b9a3bd9d9f6e13cdbc5de934e5ba797376b6ccc07e1bdb':
            errors.append('check_aliasing.rs: the match over the intrinsics at a call is not the '
                          'reviewed one (an arm may take a read-modify-write before its arm)')
    # 17-18, whole: the walk of integer words and the escape bit after a read-modify-write are pinned
    # by the digests (sha256 of `code`, stripped) of their reviewed texts.
    for name, digest in ESCAPE_DIGESTS.items():
        found = body_of(ca_fns, name, 'check_aliasing.rs').strip()
        if hashlib.sha256(found.encode()).hexdigest() != digest:
            errors.append(f'check_aliasing.rs: {name} is not the reviewed text (its digest differs)')
    for e in errors:
        print(e)
    return 1 if errors else 0

if __name__ == '__main__':
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else '.'))
