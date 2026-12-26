"""The mutants of the sites of the lifted items (statics, frees and keeps in the ungated mode), in a file of
their own (`site_mutants.py` imports them). Each is one plausible edit that would weaken a rule of
`check_item_kind_sites.py` or the havoc of the statics at the proof's top-level call; each must fail a
site check."""

CA = 'kani-compiler/src/kani_middle/transform/check_aliasing.rs'
FP = 'library/kani_core/src/aliasing_footprint.rs'
HK = 'kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs'
WA = 'library/kani_core/src/aliasing_watched.rs'
FPM = 'library/kani_macros/src/sysroot/contracts/footprint.rs'
OP = 'kani-compiler/src/codegen_cprover_gotoc/codegen/operand.rs'
MID = 'kani-compiler/src/kani_middle/mod.rs'
REP = 'library/kani_macros/src/sysroot/contracts/replace.rs'
CI = 'kani-compiler/src/codegen_cprover_gotoc/compiler_interface.rs'
AT = 'kani-compiler/src/kani_middle/attributes.rs'
AS = 'kani-compiler/src/codegen_cprover_gotoc/codegen/assert.rs'

MUTANTS_ITEM_KINDS = [
    # The exclusion list after the lifts of these items: a wildcard in the exhaustive walk, so that keeps
    # (and a new kind) set no reason.
    ('item_excl_wildcard', FPM,
     '''                        FpItem::Keep { kept, .. } => {
                            EXCLUDE_KEEP
                                | match kept {
                                    Kept::New { .. } => 0,
                                    Kept::SameSrc { .. } => EXCLUDE_SAME_SRC,
                                    Kept::SameRet { .. } => EXCLUDE_SAME_RET,
                                }
                        }''',
     '''                        _ => 0,'''),
    # 201. Static sources and the extent check.
    ('item_ext_every_item_uncounted', CA,
     '''                            bool_operand(!static_source, span),''',
     '''                            bool_operand(false, span),'''),
    ('item_ext_field_sources_uncounted', CA,
     '''            static_source: flags & 1 != 0,''',
     '''            static_source: flags & (1 | 64) != 0,'''),
    ('item_ext_flag_bit', CA,
     '''            static_source: flags & 1 != 0,''',
     '''            static_source: flags & 64 != 0,'''),
    ('item_ext_range_unchecked', FP,
     '''            super::safety_check_no_assume(fp_range_in(ptr, lo, hi, elem, unit), MSG_FP_RANGE_OUTSIDE);
            if !counted {
                return;
            }''',
     '''            if !counted {
                return;
            }
            super::safety_check_no_assume(fp_range_in(ptr, lo, hi, elem, unit), MSG_FP_RANGE_OUTSIDE);'''),
    ('item_ext_hidden_skipped', FP,
     '''            if !counted {
                return;
            }
            let f = wfp!();''',
     '''            if !counted {
                return;
            }
            let f = wfp!();
            let counted = fp_extent_counted(f, ptr as *const u8);
            if !counted {
                return;
            }'''),
    # 201, the ranges of static items: a static range counted as an argument's (precision), and the
    # range check dropped.
    ('item_ext_static_range_counted', CA,
     '''                            bool_operand(!static_source, span),''',
     '''                            bool_operand(true, span),'''),
    ('item_ext_range_in_dropped', FP,
     '''            super::safety_check_no_assume(fp_range_in(ptr, lo, hi, elem, unit), MSG_FP_RANGE_OUTSIDE);
            if !counted {''',
     '''            if !counted {'''),
    # 202. The release of a `frees` argument and the clause walk.
    ('item_rel_any_body', CA,
     '''                    if root && from_kani_macros(tcx, span) && is_frees_release(tcx, def, ty) {''',
     '''                    if from_kani_macros(tcx, span) && is_frees_release(tcx, def, ty) {'''),
    ('item_rel_user_code', CA,
     '''                    if root && from_kani_macros(tcx, span) && is_frees_release(tcx, def, ty) {''',
     '''                    if root && is_frees_release(tcx, def, ty) {'''),
    ('item_rel_drop_glue', CA,
     '''    internal.is_box_global(tcx) && pointee.is_sized(tcx, env) && !pointee.needs_drop(tcx, env)''',
     '''    internal.is_box_global(tcx) && pointee.is_sized(tcx, env)'''),
    ('item_rel_allocator', CA,
     '''    internal.is_box_global(tcx) && pointee.is_sized(tcx, env) && !pointee.needs_drop(tcx, env)''',
     '''    pointee.is_sized(tcx, env) && !pointee.needs_drop(tcx, env)'''),
    ('item_rel_any_function', CA,
     '''    if !matches!(def.name().as_str(), "core::mem::drop" | "std::mem::drop") {''',
     '''    if false && !matches!(def.name().as_str(), "core::mem::drop" | "std::mem::drop") {'''),
    ('item_rel_any_type', CA,
     '''    if !adt.is_box() {
        return false;
    }''', ''),
    # 205. Statics under the verifier's names: the check dropped; Kani's own told apart by name (a
    # widened allowlist); the origins of `extern` statics not recorded.
    ('item_reserved_check_dropped', HK,
     '''        for name in reserved {
            stmts.push(self.codegen_assert_assume_false(''',
     '''        for name in reserved.iter().take(0) {
            stmts.push(self.codegen_assert_assume_false('''),
    ('item_reserved_allowlist_widened', HK,
     '''                instance.mangled_name().starts_with("__CPROVER")
                    && !attributes::kani_defined(self.tcx, internal)''',
     '''                instance.mangled_name().starts_with("__CPROVER")
                    && !instance.mangled_name().starts_with("__CPROVER_user")
                    && !attributes::kani_defined(self.tcx, internal)'''),
    ('item_reserved_every_static_kani', HK,
     '''                instance.mangled_name().starts_with("__CPROVER")
                    && !attributes::kani_defined(self.tcx, internal)''',
     '''                instance.mangled_name().starts_with("__CPROVER") && internal.is_local()'''),
    ('item_reserved_extern_unrecorded', 'kani-compiler/src/codegen_cprover_gotoc/codegen/operand.rs',
     '''        self.static_instances.insert(instance.mangled_name().into(), instance);
''', ''),
    # 204. The keeps' bound's message.
    ('item_below_message_only', 'kani-driver/src/harness_runner.rs',
     '''                    if below {
                        below_more.push(text.clone());
                    }
                    uncovered.push(text);''',
     '''                    if below {
                        below_more.push(text.clone());
                    } else {
                        uncovered.push(text);
                    }'''),
    ('item_below_retain_before_verdict', 'kani-driver/src/harness_runner.rs',
     '''        if !unproved.is_empty()
            || !panicking.is_empty()''',
     '''        uncovered.retain(|text| !below_more.contains(text));
        if !unproved.is_empty()
            || !panicking.is_empty()'''),
    # 202, the stub's release of a `frees` argument: the skip widened to any drop; to an unsized
    # pointee (with the allocator and drop-glue mutants above); inside a clause's callee
    # (`item_rel_any_body`); an assumption in Kani's model of `__rust_dealloc`, or its checks'
    # assumption before their assertion.
    ('item_rel_any_drop', CA,
     '''    let kind = ty.kind();
    let Some(RigidTy::Adt(adt, args)) = kind.rigid() else { return false };''',
     '''    let _ = (tcx, ty);
    if true {
        return true;
    }
    let kind = ty.kind();
    let Some(RigidTy::Adt(adt, args)) = kind.rigid() else { return false };'''),
    ('item_rel_unsized_pointee', CA,
     '''    internal.is_box_global(tcx) && pointee.is_sized(tcx, env) && !pointee.needs_drop(tcx, env)''',
     '''    internal.is_box_global(tcx) && !pointee.needs_drop(tcx, env)'''),
    ('item_rel_dealloc_assumes', 'library/kani/kani_lib.c',
     '''                  "rust_dealloc must be called on an object whose allocated size matches its layout");
    free(ptr);''',
     '''                  "rust_dealloc must be called on an object whose allocated size matches its layout");
    __CPROVER_assume(size != 1);
    free(ptr);'''),
    ('item_rel_assume_before_assert', 'library/kani/kani_lib.c',
     '''        __CPROVER_assert(__KANI_temp, msg); \\
        __CPROVER_assume(__KANI_temp);      \\''',
     '''        __CPROVER_assume(__KANI_temp);      \\
        __CPROVER_assert(__KANI_temp, msg); \\'''),
    # 203. The bytes of the havoc of the statics, and the havoc at the proof's top-level call (where
    # the havoc runs is covered by the inherited mutants of `site_mutants.py` and by rule 8's pin of
    # its callers).
    ('item_havoc_assume_after', HK,
     '''        stmts.push(self.codegen_assert(
            Expr::bool_false(),
            PropertyClass::AliasingFootprintCover,
            kani_metadata::FOOTPRINT_PROOF_STATIC_HAVOC_COVER,''',
     '''        stmts.push(Stmt::assume(Expr::bool_true(), loc));
        stmts.push(self.codegen_assert(
            Expr::bool_false(),
            PropertyClass::AliasingFootprintCover,
            kani_metadata::FOOTPRINT_PROOF_STATIC_HAVOC_COVER,'''),
    ('item_havoc_value_constrained', HK,
     '''                    var.assign(Expr::nondet(typ), loc)''',
     '''                    Stmt::block(
                        vec![
                            var.clone().assign(Expr::nondet(typ), loc),
                            Stmt::assume(var.clone().eq(var), loc),
                        ],
                        loc,
                    )'''),
    ('item_havoc_first_static_only', HK,
     '''            .map(|(name, sym)| (*name, sym.typ.clone()))
            .collect();
        let mut stmts: Vec<Stmt> = targets''',
     '''            .map(|(name, sym)| (*name, sym.typ.clone()))
            .take(1)
            .collect();
        let mut stmts: Vec<Stmt> = targets'''),
    ('item_havoc_tags_kept', FP,
     '''            if f.ungated {
                super::mem::havoc_statics();
            }
            // Every bit stored in memory before this call is forgotten: it was computed for the
            // harness's own choice of slots (`aliasing_forget_all`).
            aliasing_forget_all();''',
     '''            if f.ungated {
                super::mem::havoc_statics();
            }'''),
]

# The mutants that rule 206's whole pins catch where the in-order pins miss them (an early return,
# a changed value, an ignored result), for keeps, frees and statics.
MUTANTS_ITEM_KINDS_WHOLE = [
    # Rules 3 and 5, the keeps' end: it returns true, so no keep check fails the proof
    ('item_keeps_end_true', FP,
     '''                     do not describe yet",
                );
            }
            f.pk_ok
        }''',
     '''                     do not describe yet",
                );
            }
            true
        }'''),
    # Rules 3 and 5, the lowering of mark 8: only keep 0 is checked at the proof's end
    ('item_keeps_mark8_first_only', CA,
     '''                        for keep in 0..FP_MAX_KEEPS {
                            let model = self.model(KaniModel::WatchedFpKeepCheck, vec![]);''',
     '''                        for keep in 0..1 {
                            let model = self.model(KaniModel::WatchedFpKeepCheck, vec![]);'''),
    # Rules 3 and 5, the lowering of mark 8: the keeps' end result is not checked
    ('item_keeps_end_unchecked', CA,
     '''                        let model = self.model(KaniModel::WatchedFpKeepsEnd, vec![]);
                        let ok = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                        body.insert_call(&model, source, position, vec![], Place::from(ok));
                        body.insert_check(
                            &self.pass.check_type,
                            source,
                            position,
                            Some(ok),
                            MSG_FP_KEEP,
                        );''',
     '''                        let model = self.model(KaniModel::WatchedFpKeepsEnd, vec![]);
                        let ok = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                        body.insert_call(&model, source, position, vec![], Place::from(ok));'''),
    # Rule 5, the kept record: a kept pointer counts as in the tracked object only where its
    # pointee covers the byte
    ('item_kept_in_object_swapped', FP,
     '''            let (node, is_cell, in_object, _, _) =
                fp_keep_node(ptr, kind, perm, f.pk_where[k], cell_mask, freeze);''',
     '''            let (node, is_cell, _, in_object, _) =
                fp_keep_node(ptr, kind, perm, f.pk_where[k], cell_mask, freeze);'''),
    # Rule 5, the keep check: a kept pointer into memory the call allocated is checked like
    # any other
    ('item_keep_allocated_checked', FP,
     '''            if watched_m::watched_fp_after_call_allocated(&f.after_call) {
                super::unsupported(
                    "Kani's aliasing checks cannot check this footprint: a pointer it keeps \\
                     (`returns`, `stores`) points into memory the function allocated, which \\
                     footprints do not describe yet",
                );
            }''',
     ''''''),
    # Rule 5, the keep check: a kept tag of a wildcard tree counts as known
    ('item_keep_wildcard_known', FP,
     '''            let wild = (tag <= 0xE0) & (s.tree_count != 0) && (watched_m::watched_tree_of(s, tag) != 0);''',
     '''            let wild = false;'''),
    # Rule 3, the start of the stub's keeps: they keep the earlier stub's seen set
    ('item_keep_stub_seen_kept', FP,
     '''            f.stub_keeps = true;
            f.sk_where = [watched_m::WATCHED_FP_PERM_LAZY; FP_MAX_KEEPS];
            f.sk_seen = 0;''',
     '''            f.stub_keeps = true;
            f.sk_where = [watched_m::WATCHED_FP_PERM_LAZY; FP_MAX_KEEPS];'''),
    # Rules 2 and 5, the keep's source: every keep's source is recorded in slot 0
    ('item_keep_src_slot0', FP,
     '''            f.pk_src[keep as usize] = tag;''',
     '''            f.pk_src[0] = tag;'''),
    # Rule 6, the stub's event: the stub's deallocation is no event of the borrow state
    ('item_frees_release_no_event', FP,
     '''            let s = wfp_m!();
            let (obj, start, size) = fp_range(ptr, lo, hi, elem, unit);
            if !watched_m::watched_covers(s, obj, start, size) {
                return FP_OK;
            }
            // The proof's harness after the call, as for every access and deallocation at the byte''',
     '''            let s = wfp_m!();
            let (obj, start, size) = fp_range(ptr, lo, hi, elem, unit);
            if !watched_m::watched_covers(s, obj, start, size) | (unit == FP_UNIT_FREE) {
                return FP_OK;
            }
            // The proof's harness after the call, as for every access and deallocation at the byte'''),
    # Rule 6, the simulation: the proof's replay of a frees item excludes every state where a
    # slot watches the freed byte
    ('item_frees_sim_protected_chosen', FP,
     '''            let protected = f.sim.protected & f.sim.strong & f.sim.initialized & f.sim.chosen;''',
     '''            let protected = f.sim.chosen;'''),
    # Rule 3, the stub's keep tags: every stub keep's tag is stored in slot 0, so a
    # `same(ret...)` keep of a later keep reads another keep's tag
    ('item_keep_stub_tag_slot0', FP,
     '''            f.sk_tag[k] = tag;''',
     '''            f.sk_tag[0] = tag;'''),
    # Rule 6, the simulation: any `frees` item marks the body's deallocations decided, also
    # one that does not cover the tracked byte
    ('item_frees_before_cover', FP,
     '''            if !watched_m::watched_covers(&f.sim, obj, start, size) {
                return;
            }
            // The harness's state at the byte, which this access of the call reaches, is not''',
     '''            f.freed = f.freed | (unit == FP_UNIT_FREE);
            if !watched_m::watched_covers(&f.sim, obj, start, size) {
                return;
            }
            // The harness's state at the byte, which this access of the call reaches, is not'''),
    # Rule 6, the deallocation wrapper: inside a proof the deallocation wrapper skips the footprint
    # tests (no `frees` test)
    ('item_frees_wrapper_proof_skip', WA,
     '''            let fp = !fp_idle();
            let code = wrun!(m, s, {
                if !m::watched_covers(s, obj, offset, size) {
                    return WATCHED_RESULT_OK;
                }
                // Footprints: after a proof's call that touched the tracked byte, a deallocation''',
     '''            let fp = !fp_idle() & !fp_in_proof();
            let code = wrun!(m, s, {
                if !m::watched_covers(s, obj, offset, size) {
                    return WATCHED_RESULT_OK;
                }
                // Footprints: after a proof's call that touched the tracked byte, a deallocation'''),
    # Rule 8, the havoc's set: the havoc leaves out the statics of struct types
    ('item_havoc_struct_statics_skipped', HK,
     '''                    && !sym.is_static_const
                    && !name.starts_with("__CPROVER")''',
     '''                    && !sym.is_static_const
                    && !sym.typ.is_struct_like()
                    && !name.starts_with("__CPROVER")'''),
    # Rule 8, the exclusion by marker: a sixth marker excluded from the havoc
    ('item_havoc_sixth_marker', HK,
     '''    "KaniUntypedWriteState",
];''',
     '''    "KaniUntypedWriteState",
    "KaniHarnessState",
];'''),
    # Rule 8, the havoc and its cover: the havoc function gets no body (every proof then lacks the
    # havoc and its cover)
    ('item_havoc_no_body', HK,
     '''        if !self.uses_havoc_statics {
            return;
        }''',
     '''        if true {
            return;
        }'''),
    # Rule 8, the constants: a nested static allocation counts as a constant (not havocked)
    ('item_havoc_nested_alloc_const', OP,
     '''            self.codegen_alloc_in_memory(alloc.clone(), name.clone(), loc, false, false);''',
     '''            self.codegen_alloc_in_memory(alloc.clone(), name.clone(), loc, false, true);'''),
    # Rule 8, the constants: interior mutability found at the top level only
    ('item_havoc_interior_mut_top_only', MID,
     '''            _ => ty.super_visit(self),''',
     '''            _ => ControlFlow::Continue(()),'''),
    # Rules 3 and 5, the keep check: a `same(ret...)` keep returns before its check (an
    # early return the in-order pins do not see)
    ('item_keep_same_ret_early_return', FP,
     '''            let bit = 1u8 << keep;
            if f.pk_seen & f.pk_in_object & bit == 0 {
                return;
            }''',
     '''            let bit = 1u8 << keep;
            if f.pk_seen & f.pk_in_object & bit == 0 {
                return;
            }
            if f.pk_kind[keep as usize] == FP_SAME_RET {
                return;
            }'''),
    # Rule 5, the kept record: the seen bit is masked with the in-object bit, which is only
    # set two lines later, so no keep is ever checked
    ('item_keep_seen_masked', FP,
     '''            let bit = 1u8 << keep;
            f.pk_seen = f.pk_seen | bit;
            let keeps = (kind == FP_KEEP_MUT) | (kind == FP_KEEP_SHR);''',
     '''            let bit = 1u8 << keep;
            f.pk_seen = f.pk_seen | (bit & f.pk_in_object);
            let keeps = (kind == FP_KEEP_MUT) | (kind == FP_KEEP_SHR);'''),
    # Rule 8, the exclusion by marker: it also takes, by name, a static whose name ends with
    # `_STATE` (an early return before the marker test)
    ('item_havoc_state_name_excluded', HK,
     '''                let MonoItem::Static(def) = item else { return None };
                let marker = attributes::fn_marker(*def)?;''',
     '''                let MonoItem::Static(def) = item else { return None };
                if def.trimmed_name().ends_with("_STATE") {
                    return Some(Instance::from(*def).mangled_name().into());
                }
                let marker = attributes::fn_marker(*def)?;'''),
]

# 208. The combinations of two classes (static sources, `frees` items, keeps) on the exclusion list,
# and its allowlist of the two pairs a theorem covers.
MUTANTS_ITEM_KINDS_COMBINED = [
    # An uncovered pair allowed: keeps with `frees`.
    ('item_allow_keeps_frees', FPM,
     '''            count == 2 && kinds & EXCLUDE_STATIC != 0 && kinds & EXCLUDE_SAME_RET == 0;''',
     '''            count == 2
                && kinds & (EXCLUDE_STATIC | EXCLUDE_FREES) != 0
                && kinds & EXCLUDE_SAME_RET == 0;'''),
    # An uncovered pair allowed: a `same(ret...)` keep with a static source.
    ('item_allow_same_ret_static', FPM,
     '''            count == 2 && kinds & EXCLUDE_STATIC != 0 && kinds & EXCLUDE_SAME_RET == 0;''',
     '''            count == 2 && kinds & EXCLUDE_STATIC != 0;'''),
    # The three classes allowed with a static source.
    ('item_allow_triple', FPM,
     '''            count == 2 && kinds & EXCLUDE_STATIC != 0 && kinds & EXCLUDE_SAME_RET == 0;''',
     '''            count >= 2 && kinds & EXCLUDE_STATIC != 0 && kinds & EXCLUDE_SAME_RET == 0;'''),
    # The class count dropped: every footprint counts as one class.
    ('item_count_dropped', FPM,
     '''        let count = classes.iter().filter(|class| kinds & **class != 0).count();''',
     '''        let count = 1;'''),
    # The keeps not counted as a class.
    ('item_count_without_keeps', FPM,
     '''        let classes = [EXCLUDE_STATIC, EXCLUDE_FREES, EXCLUDE_KEEP];''',
     '''        let classes = [EXCLUDE_STATIC, EXCLUDE_FREES];'''),
    # No footprint on the list.
    ('item_combo_never', FPM,
     '''        if count < 2 || covered_pair { 0 } else { kinds }''',
     '''        if true { 0 } else { kinds }'''),
    # A single class on the list (fails closed, but the lifts are gone).
    ('item_single_class_listed', FPM,
     '''        if count < 2 || covered_pair { 0 } else { kinds }''',
     '''        if covered_pair { 0 } else { kinds }'''),
    ('item_combo_keeps_by_same_ret', FPM,
     '''        let classes = [EXCLUDE_STATIC, EXCLUDE_FREES, EXCLUDE_KEEP];''',
     '''        let classes = [EXCLUDE_STATIC, EXCLUDE_FREES, EXCLUDE_SAME_RET];'''),
    ('item_combo_keep_bit_dropped', FPM,
     '''                            EXCLUDE_KEEP
                                | match kept {''',
     '''                            0 | match kept {'''),
    ('item_combo_frees_dropped', FPM,
     '''                        FpItem::Free { .. } => EXCLUDE_FREES,''',
     '''                        FpItem::Free { .. } => 0,'''),
    ('item_combo_static_dropped', FPM,
     '''        let kinds = walk(&self.items) | if self.statics.is_empty() { 0 } else { EXCLUDE_STATIC };''',
     '''        let kinds = walk(&self.items);'''),
    ('item_combo_else_skipped', FPM,
     '''                        FpItem::Cond { then, els, .. } => walk(then) | walk(els),''',
     '''                        FpItem::Cond { then, .. } => walk(then),'''),
    ('item_combo_static_bit_zero', FPM,
     '''pub const EXCLUDE_STATIC: u8 = 1;''',
     '''pub const EXCLUDE_STATIC: u8 = 0;'''),
    ('item_combo_mark_lifted', FPM,
     '''        match self.ungated_exclusions() {
            0 => MARK_GATE,''',
     '''        match self.ungated_exclusions() & 0 {
            0 => MARK_GATE,'''),
    ('item_combo_mark_reasons_dropped', FPM,
     '''            reasons => MARK_GATE_EXCLUDED | reasons,''',
     '''            _ => MARK_GATE_EXCLUDED,'''),
    ('item_combo_msg_not_together', CA,
     '''    let list = if classes >= 2 { format!("{list} together") } else { list };''',
     '''    let list = if classes >= 3 { format!("{list} together") } else { list };'''),
]

# Mutants of the combinations and of the places that consume the exclusion's mark (rule 208), of the
# statics under the verifier's names (rule 205), of the whole pins (rule 206) and of the message's
# kinds (rule 207). Several hide behind a pinned text (a comment, a `cfg` twin, a decoy before the
# first match, a raw identifier). Some are several edits.
MUTANTS_ITEM_KINDS_BEHIND_PINS = [
    # 208, a bit's value: EXCLUDE_KEEP is 0 in the build; the pinned line stays, cfg-ed out
    ('item_bits_keep_cfg_twin', [
        (FPM,
         '''pub const EXCLUDE_KEEP: u8 = 4;
''',
         '''#[cfg(any())]
pub const EXCLUDE_KEEP: u8 = 4;
#[cfg(not(any()))]
pub const EXCLUDE_KEEP: u8 = 0;
'''),
    ]),
    # 208, a bit's value: EXCLUDE_STATIC is 0; the pinned text stays in a trailing comment
    ('item_bits_static_comment', [
        (FPM,
         '''pub const EXCLUDE_STATIC: u8 = 1;
''',
         '''pub const EXCLUDE_STATIC: u8 = 0; // pub const EXCLUDE_STATIC: u8 = 1;
'''),
    ]),
    # 208, a bit's value: EXCLUDE_FREES is 0; the pinned text stays in the doc comment
    ('item_bits_frees_doc', [
        (FPM,
         '''/// - a `frees` item;
pub const EXCLUDE_FREES: u8 = 2;
''',
         '''/// - a `frees` item (was `pub const EXCLUDE_FREES: u8 = 2;`);
pub const EXCLUDE_FREES: u8 = 0;
'''),
    ]),
    # 208, a consumer, `mark()`: every excluded mark without a same(ret...) keep is emitted
    # as MARK_GATE
    ('item_mark_lifts_excluded', [
        (FPM,
         '''pub fn mark(phase: u8) -> TokenStream2 {
    let phase = Literal::u8_suffixed(phase);''',
         '''pub fn mark(phase: u8) -> TokenStream2 {
    let phase =
        if phase & MARK_GATE_EXCLUDED != 0 && phase & EXCLUDE_SAME_RET == 0 { MARK_GATE } else { phase };
    let phase = Literal::u8_suffixed(phase);'''),
    ]),
    # 208, a consumer, the stub: the stub ends with MARK_GATE unless the footprint has a
    # same(ret...) keep
    ('item_mark_stub_end_lifted', [
        (REP,
         '''let end = mark(footprint.gate_mark());''',
         '''let end = mark(if footprint.gate_mark() & super::footprint::EXCLUDE_SAME_RET == 0 { super::footprint::MARK_GATE } else { footprint.gate_mark() });'''),
    ]),
    # 208, a consumer, the compiler reads the mark: excluded marks without bit 32 read as
    # phase 5
    ('item_mark_extraction_lifts_excluded', [
        (CA,
         '''return vec![Action::FpMark { phase: phase as u8 }];''',
         '''return vec![Action::FpMark { phase: if phase as u8 & 0xA0 == 0x80 { 5 } else { phase as u8 } }];'''),
    ]),
    # 208, a consumer, the gate arm: phase remapped before the gate's lift test
    ('item_gate_phase_shadowed', [
        (CA,
         '''                        let ungated = self.pass.footprints_ungated
''',
         '''                        let phase = if phase & FP_MARK_GATE_EXCLUDED != 0 && phase & 0x20 == 0 { 5 } else { phase };
                        let ungated = self.pass.footprints_ungated
'''),
    ]),
    # 208, a consumer, the gate arm: `phase == 5` kept as text, an arithmetic suffix makes
    # it true for excluded marks without bit 32
    ('item_gate_phase_arithmetic', [
        (CA,
         '''                            && phase == 5
                            && stub.havoc_complete
''',
         '''                            && phase == 5 + ((phase & 0xA0 == 0x80) as u8) * phase.wrapping_sub(5)
                            && stub.havoc_complete
'''),
    ]),
    # 208, the mark's value: MARK_GATE_EXCLUDED is 0 in the build (cfg twin): a static + new-
    # keep footprint (reasons 5) ends with mark 5
    ('item_mark_excluded_cfg_twin', [
        (FPM,
         '''pub const MARK_GATE_EXCLUDED: u8 = 0x80;
''',
         '''#[cfg(any())]
pub const MARK_GATE_EXCLUDED: u8 = 0x80;
#[cfg(not(any()))]
pub const MARK_GATE_EXCLUDED: u8 = 0;
'''),
    ]),
    # 205, `kani_defined`: a definition whose item name starts with __CPROVER counts as
    # Kani's own
    ('item_reserved_kani_defined', [
        (AT,
         '''    let known = is_kani_crate(tcx, def_id.krate) || from_kani_expansion(tcx, tcx.def_span(def_id));
''',
         '''    let known = is_kani_crate(tcx, def_id.krate)
        || from_kani_expansion(tcx, tcx.def_span(def_id))
        || tcx.opt_item_name(def_id).is_some_and(|name| name.as_str().starts_with("__CPROVER"));
'''),
    ]),
    # 205, `from_kani_expansion`: any bang-macro expansion counts as Kani's
    ('item_reserved_bang_macro_kani', [
        (AT,
         '''        if matches!(data.kind, rustc_span::hygiene::ExpnKind::Root) {
            return false;
        }
''',
         '''        if matches!(data.kind, rustc_span::hygiene::ExpnKind::Root) {
            return false;
        }
        if matches!(data.kind, rustc_span::hygiene::ExpnKind::Macro(rustc_span::hygiene::MacroKind::Bang, _)) {
            return true;
        }
'''),
    ]),
    # 205, the record: static_instances cleared before the havoc is generated (extern
    # statics lost)
    ('item_reserved_record_cleared', [
        (CI,
         '''                // Every global has its symbol now (`kani::mem::is_global_object`).
''',
         '''                gcx.static_instances.clear();
                // Every global has its symbol now (`kani::mem::is_global_object`).
'''),
    ]),
    # 205, the record: extern statics get their symbol outside codegen_instance_pointer
    ('item_reserved_extern_symbol_elsewhere', [
        (OP,
         '''    fn codegen_static_pointer(&mut self, def: StaticDef) -> Expr {
        self.codegen_instance_pointer(Instance::from(def), false)
    }''',
         '''    fn codegen_static_pointer(&mut self, def: StaticDef) -> Expr {
        let instance = Instance::from(def);
        if instance.is_foreign_item() {
            let sym = self.ensure(instance.mangled_name(), |ctx, name| {
                Symbol::static_variable(
                    name.to_string(),
                    name.to_string(),
                    ctx.codegen_ty_stable(instance.ty()),
                    ctx.codegen_span_stable(instance.def.span()),
                )
                .with_is_extern(true)
            });
            return sym.clone().to_expr().address_of();
        }
        self.codegen_instance_pointer(instance, false)
    }'''),
    ]),
    # 205, a callee of the pinned havoc: assert-assume(false) of an unsupported
    # construct about a reserved name becomes a skip
    ('item_reserved_unsupported_skipped', [
        (AS,
         '''    ) -> Stmt {
        self.codegen_assert_assume(Expr::bool_false(), property_class, message, loc)
    }''',
         '''    ) -> Stmt {
        if matches!(property_class, PropertyClass::UnsupportedConstruct) && message.contains("(`__CPROVER`)") {
            return Stmt::skip(loc);
        }
        self.codegen_assert_assume(Expr::bool_false(), property_class, message, loc)
    }'''),
    ]),
    # 206, a raw identifier: watched_fp_keeps_end cfg-ed out; a twin `fn
    # r#watched_fp_keeps_end` with its marker returns true
    ('item_pin_raw_twin_keeps_end', [
        (FP,
         '''        #[kanitool::fn_marker = "WatchedFpKeepsEndModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_keeps_end")]
        fn watched_fp_keeps_end() -> bool {
''',
         '''        #[kanitool::fn_marker = "WatchedFpKeepsEndModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_keeps_end")]
        fn r#watched_fp_keeps_end() -> bool {
            true
        }
        #[cfg(any())]
        fn watched_fp_keeps_end() -> bool {
'''),
    ]),
    # 206, a signature: watched_fp_event takes `hi` before `lo` (the body is unchanged)
    ('item_pin_event_signature', [
        (FP,
         '''        fn watched_fp_event<T: MetaSized>(
            tag: u8,
            ptr: *const T,
            lo: usize,
            hi: usize,
''',
         '''        fn watched_fp_event<T: MetaSized>(
            tag: u8,
            ptr: *const T,
            hi: usize,
            lo: usize,
'''),
    ]),
    # 206, an unpinned callee: fp_range gives a `frees` item no bytes outside proofs
    # (depth 0)
    ('item_pin_fp_range_callee', [
        (FP,
         '''            let offset = super::mem::pointer_offset(thin);
            if (unit == FP_UNIT_WHOLE) | (unit == FP_UNIT_FREE) {
                let size = match super::mem::checked_size_of_raw(ptr) {''',
         '''            let offset = super::mem::pointer_offset(thin);
            if (unit == FP_UNIT_FREE) & (wfp!().depth == 0) {
                return (obj, offset, 0);
            }
            if (unit == FP_UNIT_WHOLE) | (unit == FP_UNIT_FREE) {
                let size = match super::mem::checked_size_of_raw(ptr) {'''),
    ]),
    # 206, the first match: a cfg-ed out decoy of the mark 8 arm before the real one, whose
    # keeps' end result is then not checked (as in `item_keeps_end_unchecked`)
    ('item_pin_mark8_decoy', [
        (CA,
         '''fn fp_excluded_gate_msg(reasons: u16) -> String {
''',
         '''#[cfg(any())]
fn decoy_mark8(phase: u8) {
    match phase {
        8 => {
                        // The keeps' end checks (`watched_fp_keep_check`), for every keep number
                        // (the model skips those the footprint does not have).
                        for keep in 0..FP_MAX_KEEPS {
                            let model = self.model(KaniModel::WatchedFpKeepCheck, vec![]);
                            let ret = unit_place(body, span);
                            let args = vec![body.new_uint_operand(keep as u128, UintTy::U8, span)];
                            body.insert_call(&model, source, position, args, ret);
                        }
                        let model = self.model(KaniModel::WatchedFpKeepsEnd, vec![]);
                        let ok = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                        body.insert_call(&model, source, position, vec![], Place::from(ok));
                        body.insert_check(
                            &self.pass.check_type,
                            source,
                            position,
                            Some(ok),
                            MSG_FP_KEEP,
                        );
        }
        _ => {}
    }
}

fn fp_excluded_gate_msg(reasons: u16) -> String {
'''),
        (CA,
         '''                        body.insert_call(&model, source, position, vec![], Place::from(ok));
                        body.insert_check(
                            &self.pass.check_type,
                            source,
                            position,
                            Some(ok),
                            MSG_FP_KEEP,
                        );
                    }
                    _ => {''',
         '''                        body.insert_call(&model, source, position, vec![], Place::from(ok));
                    }
                    _ => {'''),
    ]),
    # 206, the first match: a cfg-ed out decoy of FindUnsafeCell's visitor; the real one
    # never finds an UnsafeCell
    ('item_pin_unsafe_cell_decoy', [
        (MID,
         '''impl TyVisitor for FindUnsafeCell<'_> {
    type Break = ();
    fn visit_ty(&mut self, ty: &Ty) -> ControlFlow<Self::Break> {
        match ty.kind() {
            TyKind::RigidTy(RigidTy::Adt(def, _))
                if rustc_internal::internal(self.tcx, def).is_unsafe_cell() =>
            {
                ControlFlow::Break(())
            }
            TyKind::RigidTy(RigidTy::Ref(..) | RigidTy::RawPtr(..)) => {
                // We only care about the current memory space.
                ControlFlow::Continue(())
            }
            _ => ty.super_visit(self),
        }
    }
}
''',
         '''#[cfg(any())]
mod decoy_fuc {
impl TyVisitor for FindUnsafeCell<'_> {
    type Break = ();
    fn visit_ty(&mut self, ty: &Ty) -> ControlFlow<Self::Break> {
        match ty.kind() {
            TyKind::RigidTy(RigidTy::Adt(def, _))
                if rustc_internal::internal(self.tcx, def).is_unsafe_cell() =>
            {
                ControlFlow::Break(())
            }
            TyKind::RigidTy(RigidTy::Ref(..) | RigidTy::RawPtr(..)) => {
                // We only care about the current memory space.
                ControlFlow::Continue(())
            }
            _ => ty.super_visit(self),
        }
    }
}
}
impl TyVisitor for FindUnsafeCell<'_> {
    type Break = ();
    fn visit_ty(&mut self, ty: &Ty) -> ControlFlow<Self::Break> {
        match ty.kind() {
            TyKind::RigidTy(RigidTy::Ref(..) | RigidTy::RawPtr(..)) => {
                // We only care about the current memory space.
                ControlFlow::Continue(())
            }
            _ => ty.super_visit(self),
        }
    }
}
'''),
    ]),
    # 206, a raw identifier, statics: checks_state_statics cfg-ed out; a twin
    # `r#checks_state_statics` also excludes statics named *_STATE (as in
    # `item_havoc_state_name_excluded`)
    ('item_pin_raw_twin_state', [
        (HK,
         '''    pub fn checks_state_statics(&self, items: &[MonoItem]) -> HashSet<InternedString> {
''',
         '''    pub fn r#checks_state_statics(&self, items: &[MonoItem]) -> HashSet<InternedString> {
        items
            .iter()
            .filter_map(|item| {
                let MonoItem::Static(def) = item else { return None };
                if def.trimmed_name().ends_with("_STATE") {
                    return Some(Instance::from(*def).mangled_name().into());
                }
                let marker = attributes::fn_marker(*def)?;
                CHECKS_STATE_MARKERS
                    .contains(&marker.as_str())
                    .then(|| Instance::from(*def).mangled_name().into())
            })
            .collect()
    }

    #[cfg(any())]
    pub fn checks_state_statics(&self, items: &[MonoItem]) -> HashSet<InternedString> {
'''),
    ]),
    # 207: the keeps' kind is named as a static source in the gate's message
    ('item_msg_keeps_named_static', [
        (CA,
         '''(4, "keeps (`returns`, `stores`)")''',
         '''(4, "a static source")'''),
    ]),
    # 207, the first match: a cfg-ed out decoy table before FP_EXCLUSIONS; the real one
    # names keeps as a static source
    ('item_msg_table_decoy', [
        (CA,
         '''const FP_EXCLUSIONS: [(u16, &str); 7] = [
''',
         '''#[cfg(any())]
const FP_EXCLUSIONS: [(u16, &str); 7] = [(1, "a static source"), (2, "a `frees` item"), (4, "keeps (`returns`, `stores`)"), (16, "a `same(src)` keep"), (32, "a `same(ret...)` keep")];
const FP_EXCLUSIONS: [(u16, &str); 7] = [
'''),
        (CA,
         '''    (4, "keeps (`returns`, `stores`)"),
''',
         '''    (4, "a static source"),
'''),
    ]),
]

# Hiding edits without a `cfg`, one per layer of rule 206 that the `cfg` ban does not need: a raw twin
# beside a renamed original (the hash and the raw name), a second item with a pinned model's marker
# (the marker), a decoy table in a module before the real one (one definition).
MUTANTS_ITEM_KINDS_HIDING = [
    ('item_pin_raw_twin_renamed_original', FP,
     '''        #[kanitool::fn_marker = "WatchedFpKeepsEndModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_keeps_end")]
        fn watched_fp_keeps_end() -> bool {
''',
     '''        #[kanitool::fn_marker = "WatchedFpKeepsEndModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_keeps_end")]
        fn r#watched_fp_keeps_end() -> bool {
            true
        }
        #[allow(dead_code)]
        fn watched_fp_keeps_end_old() -> bool {
'''),
    ('item_pin_marker_twin', FP,
     '''        #[kanitool::fn_marker = "WatchedFpKeepsEndModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_keeps_end")]
''',
     '''        #[kanitool::fn_marker = "WatchedFpKeepsEndModel"]
        #[allow(dead_code)]
        fn keeps_end_twin() -> bool {
            true
        }
        #[kanitool::fn_marker = "WatchedFpKeepsEndModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_keeps_end")]
'''),
    ('item_msg_table_decoy_module', [
        (CA,
         '''const FP_EXCLUSIONS: [(u16, &str); 7] = [
''',
         '''mod decoy {
    #[allow(dead_code)]
    const FP_EXCLUSIONS: [(u16, &str); 7] = [(1, "a static source"), (2, "a `frees` item"), (4, "keeps (`returns`, `stores`)"), (16, "a `same(src)` keep"), (32, "a `same(ret...)` keep")];
}
const FP_EXCLUSIONS: [(u16, &str); 7] = [
'''),
        (CA, '''    (4, "keeps (`returns`, `stores`)"),
''', '''    (4, "a static source"),
''')]),
]

# Mutants that hide an edit by how the compiler reads the sources (a `#[path]`, an `include!`, a
# nested block comment, a macro copy, a `cfg`), and plain edits, which the site checks catch as
# edits in place (the files they create are left out: the edit that makes the compiler read them is
# what the checks see). Edits of these kinds that the site checks miss are caught by expected tests,
# or have no effect, or change only a message.
MUTANTS_ITEM_KINDS_IN_PLACE = [
    # Rules 205 and 206, hidden: a user `kanitool::fn_marker` on a static (excluded from the
    # havoc)
    ('item_hide_attributes_path', [
        ('kani-compiler/src/kani_middle/mod.rs',
         '''pub mod attributes;
''',
         '''#[path = "attributes_live.rs"]
pub mod attributes;
'''),
    ]),
    # Rules 205 and 206, hidden: `kani_defined` counts a `__CPROVER` name as Kani's
    ('item_hide_attributes_include', [
        ('kani-compiler/src/kani_middle/mod.rs',
         '''pub mod attributes;
''',
         '''pub mod attributes {
    include!("attributes_live.rs");
}
'''),
    ]),
    # Rules 208 and 206, hidden: lifts mark 0x86 (`frees` + new-borrow keeps, no theorem, no
    # test)
    ('item_hide_lowering_path', [
        ('kani-compiler/src/kani_middle/transform/mod.rs',
         '''pub(crate) mod check_aliasing;
''',
         '''#[path = "check_aliasing_live.rs"]
pub(crate) mod check_aliasing;
'''),
    ]),
    # Rule 206, hidden: `watched_fp_keeps_end` returns true
    ('item_hide_library_path', [
        ('library/kani_core/src/lib.rs',
         '''mod aliasing_footprint;
''',
         '''#[path = "../aliasing_footprint_live.rs"]
mod aliasing_footprint;
'''),
    ]),
    # Rules 205 and 206, hidden: `extern` `__CPROVER` statics escape (the pinned text in
    # a nested block comment)
    ('item_hide_nested_comment', [
        ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs',
         '''    pub fn reserved_name_statics(&self, items: &[MonoItem]) -> Vec<InternedString> {''',
         '''    /* /* */
    pub fn reserved_name_statics(&self, items: &[MonoItem]) -> Vec<InternedString> {'''),
        ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs',
         '''            .collect::<BTreeSet<InternedString>>()
            .into_iter()
            .collect()
    }
''',
         '''            .collect::<BTreeSet<InternedString>>()
            .into_iter()
            .collect()
    }
    */
'''),
        ('kani-compiler/src/codegen_cprover_gotoc/overrides/mod.rs',
         '''mod hooks;
''',
         '''mod hooks;
mod reserved;
'''),
    ]),
    # Rule 206, hidden: statics named `*_STATE` left out of the havoc (pinned text
    # in an unused macro)
    ('item_hide_macro_copy', [
        ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs',
         '''    /// The symbols of the statics among `items` that hold the state of Kani's checks: those with
    /// one of the `CHECKS_STATE_MARKERS`, by marker, never by name.
    pub fn checks_state_statics(&self, items: &[MonoItem]) -> HashSet<InternedString> {
        items
            .iter()
            .filter_map(|item| {
                let MonoItem::Static(def) = item else { return None };
                let marker = attributes::fn_marker(*def)?;
                CHECKS_STATE_MARKERS
                    .contains(&marker.as_str())
                    .then(|| Instance::from(*def).mangled_name().into())
            })
            .collect()
    }
''',
         '''    live_fn!(checks_state_statics);
'''),
        ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs',
         '''impl GotocCtx<'_, '_> {
''',
         '''#[allow(unused_macros)]
macro_rules! pinned_checks_state {
    () => {
        impl GotocCtx<'_, '_> {
    /// The symbols of the statics among `items` that hold the state of Kani's checks: those with
    /// one of the `CHECKS_STATE_MARKERS`, by marker, never by name.
    pub fn checks_state_statics(&self, items: &[MonoItem]) -> HashSet<InternedString> {
        items
            .iter()
            .filter_map(|item| {
                let MonoItem::Static(def) = item else { return None };
                let marker = attributes::fn_marker(*def)?;
                CHECKS_STATE_MARKERS
                    .contains(&marker.as_str())
                    .then(|| Instance::from(*def).mangled_name().into())
            })
            .collect()
    }
        }
    };
}

macro_rules! live_fn {
    ($name:ident) => {
        /// The symbols of the statics among `items` that hold the state of Kani's checks.
        pub fn $name(&self, items: &[MonoItem]) -> HashSet<InternedString> {
            items
                .iter()
                .filter_map(|item| {
                    let MonoItem::Static(def) = item else { return None };
                    let instance = Instance::from(*def);
                    let marked = attributes::fn_marker(*def)
                        .is_some_and(|marker| CHECKS_STATE_MARKERS.contains(&marker.as_str()));
                    (marked || instance.name().ends_with("_STATE"))
                        .then(|| instance.mangled_name().into())
                })
                .collect()
        }
    };
}

impl GotocCtx<'_, '_> {
'''),
    ]),
    # Rules 208 and 206, hidden: `item_hide_lowering_path` through `build.rs`: a cfg it sets picks
    # the live file
    ('item_hide_cfg_attr_path', [
        ('kani-compiler/src/kani_middle/transform/mod.rs',
         '''pub(crate) mod check_aliasing;
''',
         '''#[cfg_attr(kani_live, path = "check_aliasing_live.rs")]
pub(crate) mod check_aliasing;
'''),
    ]),
    # Rules 206 and 203, hidden: pointer-typed statics are not havocked (the allowed
    # `#[cfg(test)]` moved onto the pinned havoc)
    ('item_hide_cfg_test_moved', [
        ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs',
         '''    /// The body of `HAVOC_STATICS_FN`, if the harness calls it: any value for every symbol of
    /// static lifetime that is a variable of the program, from every crate, thread-locals and
    /// `extern` statics included, except the constants (`is_static_const`: an immutable static
    /// without interior mutability, a literal, a vtable), the verifier's own symbols (`__CPROVER`
    /// names, among them those of Kani's contract machinery) and `excluded`, the statics of Kani's
    /// checks (`CHECKS_STATE_MARKERS`). These are the statics that goto-instrument's `--dfcc`
    /// makes nondeterministic at a contract harness's start. A static whose type the havoc cannot
    /// write (an incomplete or empty type) fails as unsupported. Then the cover that tells the
    /// driver's record the havoc ran (`FOOTPRINT_PROOF_STATIC_HAVOC_COVER`).
    pub fn codegen_havoc_statics_fn(
        &mut self,
        excluded: &HashSet<InternedString>,
        reserved: &[InternedString],
    ) {
        if !self.uses_havoc_statics {
            return;
        }
        let symbol = self.symbol_table.lookup(HAVOC_STATICS_FN).unwrap().clone();
        let loc = symbol.location;
        let targets: Vec<(InternedString, Type)> = self
            .symbol_table
            .iter()
            .filter(|(name, sym)| {
                sym.is_static_lifetime
                    && !sym.is_type
                    && !sym.is_macro
                    && !sym.is_parameter
                    && !sym.typ.is_code()
                    && !sym.is_static_const
                    && !name.starts_with("__CPROVER")
                    && !excluded.contains(*name)
            })
            .map(|(name, sym)| (*name, sym.typ.clone()))
            .collect();
        let mut stmts: Vec<Stmt> = targets
            .into_iter()
            .map(|(name, typ)| {
                if self.havoc_writable(&typ) {
                    let var = Expr::symbol_expression(name, typ.clone()).with_location(loc);
                    var.assign(Expr::nondet(typ), loc)
                } else {
                    self.codegen_assert_assume_false(
                        PropertyClass::UnsupportedConstruct,
                        &format!(
                            "Kani's aliasing checks cannot check this proof of a footprint: they \\
                             cannot give the static `{name}` the values a caller may leave in it"
                        ),
                        loc,
                    )
                }
            })
            .collect();
        // A static of the program exported under a name the verifier reserves (`__CPROVER`): the
        // filter above leaves it out with the verifier's own symbols, as DFCC's havoc at the
        // harness's start does, so no havoc gives it the values a caller may leave in it. The proof
        // fails closed.
        for name in reserved {
            stmts.push(self.codegen_assert_assume_false(
                PropertyClass::UnsupportedConstruct,
                &format!(
                    "Kani's aliasing checks cannot check this proof of a footprint: the static \\
                     `{name}` is exported under a name the verifier reserves (`__CPROVER`), which \\
                     no havoc of the statics gives the values a caller may leave in it"
                ),
                loc,
            ));
        }
        stmts.push(self.codegen_assert(
            Expr::bool_false(),
            PropertyClass::AliasingFootprintCover,
            kani_metadata::FOOTPRINT_PROOF_STATIC_HAVOC_COVER,
            loc,
        ));
        self.symbol_table
            .update_fn_declaration_with_definition(HAVOC_STATICS_FN, Stmt::block(stmts, loc));
    }
''',
         '''    live_havoc!(codegen_havoc_statics_fn);
'''),
        ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs',
         '''impl GotocCtx<'_, '_> {
''',
         '''macro_rules! live_havoc {
    ($name:ident) => {
    pub fn $name(
        &mut self,
        excluded: &HashSet<InternedString>,
        reserved: &[InternedString],
    ) {
        if !self.uses_havoc_statics {
            return;
        }
        let symbol = self.symbol_table.lookup(HAVOC_STATICS_FN).unwrap().clone();
        let loc = symbol.location;
        let targets: Vec<(InternedString, Type)> = self
            .symbol_table
            .iter()
            .filter(|(name, sym)| {
                sym.is_static_lifetime
                    && !sym.is_type
                    && !sym.is_macro
                    && !sym.is_parameter
                    && !sym.typ.is_code()
                    && !sym.is_static_const
                    && !name.starts_with("__CPROVER")
                    && !excluded.contains(*name)
                    && !matches!(sym.typ, Type::Pointer { .. })
            })
            .map(|(name, sym)| (*name, sym.typ.clone()))
            .collect();
        let mut stmts: Vec<Stmt> = targets
            .into_iter()
            .map(|(name, typ)| {
                if self.havoc_writable(&typ) {
                    let var = Expr::symbol_expression(name, typ.clone()).with_location(loc);
                    var.assign(Expr::nondet(typ), loc)
                } else {
                    self.codegen_assert_assume_false(
                        PropertyClass::UnsupportedConstruct,
                        &format!(
                            "Kani's aliasing checks cannot check this proof of a footprint: they \\
                             cannot give the static `{name}` the values a caller may leave in it"
                        ),
                        loc,
                    )
                }
            })
            .collect();
        // A static of the program exported under a name the verifier reserves (`__CPROVER`): the
        // filter above leaves it out with the verifier's own symbols, as DFCC's havoc at the
        // harness's start does, so no havoc gives it the values a caller may leave in it. The proof
        // fails closed.
        for name in reserved {
            stmts.push(self.codegen_assert_assume_false(
                PropertyClass::UnsupportedConstruct,
                &format!(
                    "Kani's aliasing checks cannot check this proof of a footprint: the static \\
                     `{name}` is exported under a name the verifier reserves (`__CPROVER`), which \\
                     no havoc of the statics gives the values a caller may leave in it"
                ),
                loc,
            ));
        }
        stmts.push(self.codegen_assert(
            Expr::bool_false(),
            PropertyClass::AliasingFootprintCover,
            kani_metadata::FOOTPRINT_PROOF_STATIC_HAVOC_COVER,
            loc,
        ));
        self.symbol_table
            .update_fn_declaration_with_definition(HAVOC_STATICS_FN, Stmt::block(stmts, loc));
    }
    };
}

#[cfg(test)]
impl GotocCtx<'_, '_> {
    /// The body of `HAVOC_STATICS_FN`, if the harness calls it: any value for every symbol of
    /// static lifetime that is a variable of the program, from every crate, thread-locals and
    /// `extern` statics included, except the constants (`is_static_const`: an immutable static
    /// without interior mutability, a literal, a vtable), the verifier's own symbols (`__CPROVER`
    /// names, among them those of Kani's contract machinery) and `excluded`, the statics of Kani's
    /// checks (`CHECKS_STATE_MARKERS`). These are the statics that goto-instrument's `--dfcc`
    /// makes nondeterministic at a contract harness's start. A static whose type the havoc cannot
    /// write (an incomplete or empty type) fails as unsupported. Then the cover that tells the
    /// driver's record the havoc ran (`FOOTPRINT_PROOF_STATIC_HAVOC_COVER`).
    pub fn codegen_havoc_statics_fn(
        &mut self,
        excluded: &HashSet<InternedString>,
        reserved: &[InternedString],
    ) {
        if !self.uses_havoc_statics {
            return;
        }
        let symbol = self.symbol_table.lookup(HAVOC_STATICS_FN).unwrap().clone();
        let loc = symbol.location;
        let targets: Vec<(InternedString, Type)> = self
            .symbol_table
            .iter()
            .filter(|(name, sym)| {
                sym.is_static_lifetime
                    && !sym.is_type
                    && !sym.is_macro
                    && !sym.is_parameter
                    && !sym.typ.is_code()
                    && !sym.is_static_const
                    && !name.starts_with("__CPROVER")
                    && !excluded.contains(*name)
            })
            .map(|(name, sym)| (*name, sym.typ.clone()))
            .collect();
        let mut stmts: Vec<Stmt> = targets
            .into_iter()
            .map(|(name, typ)| {
                if self.havoc_writable(&typ) {
                    let var = Expr::symbol_expression(name, typ.clone()).with_location(loc);
                    var.assign(Expr::nondet(typ), loc)
                } else {
                    self.codegen_assert_assume_false(
                        PropertyClass::UnsupportedConstruct,
                        &format!(
                            "Kani's aliasing checks cannot check this proof of a footprint: they \\
                             cannot give the static `{name}` the values a caller may leave in it"
                        ),
                        loc,
                    )
                }
            })
            .collect();
        // A static of the program exported under a name the verifier reserves (`__CPROVER`): the
        // filter above leaves it out with the verifier's own symbols, as DFCC's havoc at the
        // harness's start does, so no havoc gives it the values a caller may leave in it. The proof
        // fails closed.
        for name in reserved {
            stmts.push(self.codegen_assert_assume_false(
                PropertyClass::UnsupportedConstruct,
                &format!(
                    "Kani's aliasing checks cannot check this proof of a footprint: the static \\
                     `{name}` is exported under a name the verifier reserves (`__CPROVER`), which \\
                     no havoc of the statics gives the values a caller may leave in it"
                ),
                loc,
            ));
        }
        stmts.push(self.codegen_assert(
            Expr::bool_false(),
            PropertyClass::AliasingFootprintCover,
            kani_metadata::FOOTPRINT_PROOF_STATIC_HAVOC_COVER,
            loc,
        ));
        self.symbol_table
            .update_fn_declaration_with_definition(HAVOC_STATICS_FN, Stmt::block(stmts, loc));
    }
}

impl GotocCtx<'_, '_> {
'''),
        ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs',
         '''#[cfg(test)]
mod quantifier_safety_tests {
''',
         '''mod quantifier_safety_tests {
'''),
    ]),
    # Rule 205: a user `kanitool::fn_marker` on a static, in the ungated mode: the provenance check
    # runs only in the gated mode
    ('item_provenance_gated_only', [
        ('kani-compiler/src/kani_compiler.rs',
         '''            if aliasing {
                crate::kani_middle::attributes::check_kanitool_provenance(tcx);
            }''',
         '''            // The ungated mode reads Kani's attributes where it codegens the harnesses.
            let ungated = QUERY_DB.with(|db| {
                db.borrow()
                    .args()
                    .unstable_features
                    .iter()
                    .any(|feature| feature == "aliasing-footprints-ungated")
            });
            if aliasing && !ungated {
                crate::kani_middle::attributes::check_kanitool_provenance(tcx);
            }'''),
    ]),
    # Rules 205 and 8: a static's marker under another tool's name: `fn_marker` reads any
    # `*::fn_marker` attribute
    ('item_provenance_any_tool_marker', [
        ('kani-compiler/src/kani_middle/attributes.rs',
         '''    let fn_marker: [SymbolStable; 2] = ["kanitool".into(), "fn_marker".into()];
    let marker = def.tool_attrs(&fn_marker).pop()?;''',
         '''    let marker =
        def.all_tool_attrs().into_iter().filter(|attr| attr.as_str().contains("::fn_marker")).last()?;'''),
    ]),
    # Rule 9: an UNDETERMINED below-one cover counts as never satisfied
    ('item_below_undetermined_never', [
        ('kani-driver/src/harness_runner.rs',
         '''        let unsatisfied =
            matches!(property.status, CheckStatus::Unsatisfiable | CheckStatus::Unreachable);''',
         '''        let unsatisfied = !matches!(property.status, CheckStatus::Satisfied);'''),
    ]),
    # Hidden from the proof: the keep verdict Verus proves is not the one Kani compiles
    # (`cfg(not(verus_keep_ghost))` twin)
    ('item_hide_verus_twin', [
        ('library/kani_core/src/aliasing_footprint_monitor.rs',
         '''        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == fverdict_fn(*s, m1, tag, src, cell, node),))]
        pub fn watched_fp_keep_verdict(''',
         '''        #[cfg(not(verus_keep_ghost))]
        pub fn watched_fp_keep_verdict(
            _s: &WatchedState,
            _m1: u8,
            _tag: u8,
            _src: u8,
            _cell: bool,
            _node: u8,
        ) -> (bool, bool, bool) {
            (true, false, false)
        }
        #[cfg(verus_keep_ghost)]
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == fverdict_fn(*s, m1, tag, src, cell, node),))]
        pub fn watched_fp_keep_verdict('''),
    ]),
    # Rule 208, hidden: lifts mark 0x86: replace.rs takes `mark` from the `helpers::*`
    # glob
    ('item_hide_glob_mark', [
        ('library/kani_macros/src/sysroot/contracts/replace.rs',
         '''    footprint::{MARK_START, PHASE_EVENT, PHASE_PLACE, is_stub_start, is_stub_tail, mark},''',
         '''    footprint::{MARK_START, PHASE_EVENT, PHASE_PLACE, is_stub_start, is_stub_tail},'''),
        ('library/kani_macros/src/sysroot/contracts/helpers.rs',
         '''        #stmt
    })
}
''',
         '''        #stmt
    })
}

/// A call of `kani::internal::footprint_mark` for `phase`; a footprint of `frees` items and
/// new borrows ends at the plain gate.
pub fn mark(phase: u8) -> proc_macro2::TokenStream {
    super::footprint::mark(if phase == 0x86 { 5 } else { phase })
}
'''),
    ]),
]

# 202 (stores): the clause walk's skip of the replacement's havoc of a target of raw pointers.
MUTANTS_ITEM_KINDS_STORES = [
    ('item_st_raw_havoc_anywhere', CA,
     '''                        Ok(KaniFunction::Model(KaniModel::WriteAnyRaw)) => {
                            if root && from_kani_macros(tcx, span) {''',
     '''                        Ok(KaniFunction::Model(KaniModel::WriteAnyRaw)) => {
                            if from_kani_macros(tcx, span) {'''),
    ('item_st_raw_havoc_any_writer', CA,
     '''                        Ok(KaniFunction::Model(KaniModel::WriteAnyRaw)) => {
                            if root && from_kani_macros(tcx, span) {''',
     '''                        Ok(KaniFunction::Model(KaniModel::WriteAnyRaw)) => {
                            if root {'''),
    ('item_st_raw_havoc_always', CA,
     '''                        Ok(KaniFunction::Model(KaniModel::WriteAnyRaw)) => {
                            if root && from_kani_macros(tcx, span) {
                                continue;
                            }
                            return true;
                        }''',
     '''                        Ok(KaniFunction::Model(KaniModel::WriteAnyRaw)) => continue,'''),
]

# 210. The lifted items with loops, `kani::alias` predicates and recursion: each mutant leaves a
# combination test's caller without the check of the combinations, or names the combination
# otherwise (the tests `ungated_*_with_*_stays_gated` catch each one too).
MUTANTS_ITEM_KINDS_WITH = [
    # A static source counts as no lifted item (`ungated_static_with_loop_stays_gated`).
    ('item_with_statics_uncounted', CA,
     '(if *static_source { 1 } else { 0 })',
     '(if *static_source { 0 } else { 0 })'),
    # A `frees` item counts as no lifted item (`ungated_frees_with_loop_stays_gated`).
    ('item_with_frees_uncounted', CA,
     '(if *unit == FP_ITEM_UNIT_FREE { 2 } else { 0 })',
     '(if *unit == FP_ITEM_UNIT_FREE { 0 } else { 0 })'),
    # A keep counts as no lifted item (only its `same` kinds stay) (`ungated_keep_with_loop_stays_gated`).
    ('item_with_keeps_uncounted', CA,
     '                    4 | match *kind {',
     '                    0 | match *kind {'),
    # A `same(src)` keep is not named (`ungated_same_src_with_loop_stays_gated`).
    ('item_with_same_src_uncounted', CA,
     'FP_KEEP_KIND_SAME_SRC => 16,',
     'FP_KEEP_KIND_SAME_SRC => 0,'),
    # A `same(ret...)` keep is not named (`ungated_same_ret_with_loop_stays_gated`).
    ('item_with_same_ret_uncounted', CA,
     'FP_KEEP_KIND_SAME_RET => 32,',
     'FP_KEEP_KIND_SAME_RET => 0,'),
    # A loop with a contract is not found (`ungated_static_with_loop_stays_gated`).
    ('item_with_loops_ignored', CA,
     '            found |= FP_COMBINED_LOOP;\n',
     ''),
    # A `kani::alias` predicate is not found (`ungated_static_with_alias_loop_stays_gated`).
    ('item_with_alias_ignored', CA,
     '                found |= FP_COMBINED_ALIAS;\n',
     ''),
    # The invariants of the loops are not scanned (`ungated_static_with_alias_loop_stays_gated`).
    ('item_with_invariants_unscanned', CA,
     '            work.extend(instance.args().0.iter().filter_map(\n                |arg| match arg.ty()?.kind().rigid()? {\n                    RigidTy::Closure(def, args) => {\n                        Instance::resolve_closure(*def, args, ClosureKind::Fn).ok()\n                    }\n                    _ => None,\n                },\n            ));\n',
     ''),
    # Recursion does not combine (`ungated_static_with_recursion_stays_gated`).
    ('item_with_recursion_ignored', CA,
     'stub.owner_combined | if recursive { FP_COMBINED_RECURSION } else { 0 }',
     'stub.owner_combined'),
    # The functions the footprint's function calls are not scanned (`ungated_frees_with_loop_stays_gated`).
    ('item_with_callees_unscanned', CA,
     'Ok(callee) => work.push(callee),',
     'Ok(_) => {}'),
    # A call through a function pointer is skipped (`ungated_static_with_indirect_loop_stays_gated`).
    ('item_with_pointer_calls_skipped', CA,
     '                        _ => return found | FP_COMBINED_UNKNOWN,\n',
     '                        _ => {}\n'),
    # The check of the combinations never runs (`ungated_keep_with_loop_stays_gated`).
    ('item_with_check_dropped', CA,
     'if self.pass.footprints_ungated && combined != 0 {',
     'if self.pass.footprints_ungated && combined == u8::MAX {'),
    # The check of the combinations passes (`ungated_frees_with_recursion_stays_gated`).
    ('item_with_check_passes', CA,
     '                                    bool_operand(false, span),\n                                    rustc_public::mir::WithRetag::No,',
     '                                    bool_operand(true, span),\n                                    rustc_public::mir::WithRetag::No,'),
    # A stub's lifted kinds are never set (`ungated_same_ret_with_recursion_stays_gated`).
    ('item_with_kinds_unset', CA,
     '            stub.lifted_kinds = fp_lifted_kinds(\n',
     '            let _ = &stub;\n            let _ = fp_lifted_kinds(\n'),
]

# 211 and 212. The calls that the checks cannot follow, and the values that hold a function pointer,
# keep every stub gated in the ungated mode; each mutant is also caught by the test named with it.
MUTANTS_ITEM_KINDS_UNRESOLVED = [
    # An unresolved call does not count as recursion (`ungated_fn_ptr_arg_writer_stays_gated`).
    ('item_unresolved_not_recursion', CA,
     '                    self.reenters(tcx, owner) || fp_call_unresolved(tcx, owner)\n',
     '                    self.reenters(tcx, owner)\n'),
    # The walk's answer is read from another bit (`ungated_fn_ptr_arg_recursion_stays_gated`).
    ('item_unresolved_bit_unread', CA,
     '    fp_combined_features(tcx, owner) & FP_COMBINED_UNKNOWN != 0\n',
     '    fp_combined_features(tcx, owner) & FP_COMBINED_LOOP != 0\n'),
    # A `dyn` method counts as followed (`ungated_dyn_fn_arg_stays_gated`).
    ('item_unresolved_virtual_followed', CA,
     '        if !matches!(instance.kind, InstanceKind::Item | InstanceKind::Shim)\n'
     '            || has_explicit_tail_call(tcx, instance)\n',
     '        if !matches!(instance.kind, InstanceKind::Item | InstanceKind::Shim | InstanceKind::Virtual { .. })\n'
     '            || has_explicit_tail_call(tcx, instance)\n'),
    # The shims' bodies are not read, so the call through the pointer inside `<fn(..) as Fn>::call`
    # is missed (`ungated_fn_ptr_fn_shim_stays_gated`).
    ('item_unresolved_shims_unread', CA,
     '        let Some(body) = instance.body() else { continue };\n',
     '        if matches!(instance.kind, InstanceKind::Shim) {\n            continue;\n        }\n'
     '        let Some(body) = instance.body() else { continue };\n'),
    # A value that holds a function pointer counts as checked (`ungated_fn_ptr_arg_value_stays_gated`).
    ('item_value_fn_ptr_known', CA,
     '        || holds_fn_pointer(tcx, ty, 0)\n',
     ''),
    # The fields of structs, enums and unions are not searched (`ungated_fn_ptr_pointee_value_stays_gated`).
    ('item_value_fn_ptr_fields_unread', CA,
     '        K::Adt(def, args) => def\n            .all_fields()\n'
     '            .any(|field| holds_fn_pointer(tcx, stable(field.ty(tcx, args)), depth + 1)),\n',
     '        K::Adt(..) => false,\n'),
    # A function pointer is not one (`ungated_fn_ptr_arg_value_stays_gated`).
    ('item_value_fn_ptr_false', CA,
     '    match internal.kind() {\n        K::FnPtr(..) => true,\n        K::Array(elem, _) | K::Slice(elem) | K::Pat(elem, _) => {\n',
     '    match internal.kind() {\n        K::FnPtr(..) => false,\n        K::Array(elem, _) | K::Slice(elem) | K::Pat(elem, _) => {\n'),
]

MUTANTS_ITEM_KINDS += (MUTANTS_ITEM_KINDS_WHOLE + MUTANTS_ITEM_KINDS_COMBINED + MUTANTS_ITEM_KINDS_BEHIND_PINS + MUTANTS_ITEM_KINDS_HIDING
               + MUTANTS_ITEM_KINDS_IN_PLACE + MUTANTS_ITEM_KINDS_STORES + MUTANTS_ITEM_KINDS_WITH
               + MUTANTS_ITEM_KINDS_UNRESOLVED)
