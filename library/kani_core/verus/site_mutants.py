#!/usr/bin/env python3
"""Check that the site checks catch plausible edits of the sites they pin (the script-based test
`aliasing_site_mutants` runs this).

usage: site_mutants.py <kani repository root>

Each mutant is one textual edit of the source, or a few in order, that would weaken the ungated
mode's gate (a precision edit, a cost edit, a refactoring that drops a case, an edit that hides
behind a pinned text). The script copies the sources the site checks read into a scratch directory,
checks that every site check passes on the copy, then, for each mutant, applies its edit, runs the
site checks until one fails, and restores the file. A mutant passes if every site check still
passes: then no check pins what it changes. A mutant whose text is not found in the source fails
too: the code moved, and the mutant must follow it.
Exit status 0 when every site check passes on the source and every mutant fails one of them."""
import os, shutil, subprocess, sys, tempfile

CA = 'kani-compiler/src/kani_middle/transform/check_aliasing.rs'
FP = 'library/kani_core/src/aliasing_footprint.rs'
HK = 'kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs'
RV = 'kani-compiler/src/codegen_cprover_gotoc/codegen/rvalue.rs'
RN = 'kani-driver/src/harness_runner.rs'
CI = 'kani-compiler/src/codegen_cprover_gotoc/compiler_interface.rs'
AL = 'library/kani_core/src/aliasing.rs'
CV = 'kani-compiler/src/kani_middle/transform/check_values.rs'
CE = 'kani-compiler/src/kani_middle/clause_exits.rs'
MO = 'kani-compiler/src/kani_middle/transform/mod.rs'
AS = 'kani-compiler/src/codegen_cprover_gotoc/codegen/assert.rs'
CC = 'kani-driver/src/call_cbmc.rs'
ST = 'kani-compiler/src/codegen_cprover_gotoc/codegen/statement.rs'
CK = 'library/kani_macros/src/sysroot/contracts/check.rs'
BD = 'kani-compiler/src/kani_middle/transform/body.rs'
FPM = 'library/kani_macros/src/sysroot/contracts/footprint.rs'
LIB = 'library/kani_core/src/lib.rs'
IN = 'kani-compiler/src/codegen_cprover_gotoc/codegen/intrinsic.rs'
KM = 'kani-compiler/src/kani_middle/mod.rs'
WA = 'library/kani_core/src/aliasing_watched.rs'
CHK = 'library/kani_macros/src/sysroot/contracts/check.rs'
REP = 'library/kani_macros/src/sysroot/contracts/replace.rs'
CON = 'kani-compiler/src/codegen_cprover_gotoc/codegen/contract.rs'
MEM = 'library/kani_core/src/mem.rs'
GI = 'kani-driver/src/call_goto_instrument.rs'
OP = 'kani-compiler/src/codegen_cprover_gotoc/codegen/operand.rs'
CU = 'kani-compiler/src/kani_middle/codegen_units.rs'
OP = 'kani-compiler/src/codegen_cprover_gotoc/codegen/operand.rs'
SV = 'kani-compiler/src/codegen_cprover_gotoc/codegen/static_var.rs'
DIRS = ['kani-compiler/src', 'kani-driver/src', 'kani_metadata/src', 'library/kani_core/src',
        'library/kani_core/verus', 'library/kani_macros/src', 'library/kani',
        'cprover_bindings/src',
        # The tests' expected output, which `check_loop_sites.py` reads (rule 345).
        'tests/expected', 'tests/script-based-pre']
# Of these, only the expected files: the tests' other files and their builds are not read.
EXPECTED_ONLY = {'tests/expected', 'tests/script-based-pre'}
VERUS = 'library/kani_core/verus'
# Each site check, with the argument it takes (the root, or the library's sources).
CHECKS = [('check_escape_sites.py', '.'), ('check_global_sites.py', '.'),
          ('check_total_sites.py', '.'), ('check_event_sites.py', '.'),
          ('check_count_sites.py', '.'), ('check_keep_sites.py', 'library/kani_core/src'),
          ('check_after_call_sites.py', 'library/kani_core/src'), ('check_item_kind_sites.py', '.'),
          ('check_loop_sites.py', '.')]

MUTANTS = [
    # The placement check's lowering.
    ('the placement check counts no incomplete argument', CA,
     '''                if !self.flat_paths_complete(ty)
                    || (self.pass.footprints_ungated && !self.prov_complete(ty, false))
                {''',
     '''                if false && !self.flat_paths_complete(ty) {'''),
    ('the placement check counts an argument complete without the provenance walk', CA,
     '''                if !self.flat_paths_complete(ty)
                    || (self.pass.footprints_ungated && !self.prov_complete(ty, false))
                {''',
     '''                if !self.flat_paths_complete(ty) {'''),
    ('the placement check drops the stored pointers', CA,
     '''                    for stored in self.stored_pointers(body, &Place::from(local), ty, &path) {
                        let action = match stored {''',
     '''                    for stored in self.stored_pointers(body, &Place::from(local), ty, &path)
                        .into_iter()
                        .take(0)
                    {
                        let action = match stored {'''),
    ('the placement check skips the first argument', CA,
     '''            let exempt = if window_ptrs == 1 { window } else { 0 };
            for local in 1..=body.arg_count() {''',
     '''            let exempt = if window_ptrs == 1 { window } else { 0 };
            for local in 2..=body.arg_count() {'''),
    ('the placement check reads no metadata word', CA,
     '''                        Some(leaf) if self.is_dyn_wide(leaf) => Some(1),
''', ''),
    ('a protected tag does not count', FP,
     '''            let size = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => size,
                None => {
                    f.a_unknown = true;''',
     '''            if tag == 1 {
                return;
            }
            let size = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => size,
                None => {
                    f.a_unknown = true;'''),
    ('the placement check skips more pointers than the null one', FP,
     '''            if thin.is_null() || super::mem::pointer_object(thin) != s.tracked_object_id {''',
     '''            if (thin as usize) < 4096 || super::mem::pointer_object(thin) != s.tracked_object_id {'''),
    ('the extent check counts the null pointers', FP,
     '''            let thin = ptr as *const u8;
            if thin.is_null() {
                return;
            }
            let obj = super::mem::pointer_object(thin);''',
     '''            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);'''),
    ('the separate check skips the pointers of the first allocation', FP,
     '''            if (ptr as *const u8).is_null() {
                return;
            }
            if f.sep_n as usize >= FP_MAX_SEP {''',
     '''            if (ptr as *const u8).is_null() || super::mem::pointer_object(ptr as *const u8) == 1 {
                return;
            }
            if f.sep_n as usize >= FP_MAX_SEP {'''),
    ('an argument word counts nothing', FP,
     '''            if super::mem::pointer_object(ptr) == wfp_m!().tracked_object_id {
                wfp!().a_unknown = true;
            }''', ''),
    ('two pointers covered by the separate call', FP,
     '            f.covered = known & ((f.a_count <= 1) | generated);',
     '            f.covered = known & ((f.a_count <= 2) | generated);'),
    ('the extent check no longer compares its count', FP,
     '                & (f.e_count == f.a_count)\n', ''),
    # The gate.
    ('the fragment drops havocked loop heads', FP,
     '            let fragment = fragment & !f.loop_havocked;\n',
     '            let fragment = fragment;\n'),
    ('the fragment drops pointers made from integers', FP,
     '            let fragment = !f.exposed_before_stub & !wfp_m!().exposed_values;',
     '            let fragment = !f.exposed_before_stub & true;'),
    ('the fragment drops the heads of loops with a contract', FP,
     '            let fragment = fragment & !fp_past_loop_head();\n', ''),
    ('the loop head flag reads false', FP,
     '''        fn fp_past_loop_head() -> bool {
            unsafe { WATCHED_PAST_LOOP_HEAD }
        }''',
     '''        fn fp_past_loop_head() -> bool {
            false
        }'''),
    ('the escape check passes', FP,
     '            (wfp_calls!(spec) != 0) || !unsafe { WATCHED_FP_ESCAPED_AT_CALL }',
     '            (wfp_calls!(spec) != 0) || !unsafe { WATCHED_FP_ESCAPED_AT_CALL } || true'),
    ('the check of globals only for two pointers', FP,
     '                (f.a_count > 0) && super::mem::is_global_object(wfp_m!().tracked_object_id);',
     '                (f.a_count > 1) && super::mem::is_global_object(wfp_m!().tracked_object_id);'),
    # The proof's separate case.
    ('an empty pointee is tight', FP,
     '''            if end == 0 {
                return false;
            }''',
     '''            if end == 0 {
                return true;
            }'''),
    ('a small pointee is tight', FP,
     '''            if end == 0 {
                return false;
            }''',
     '''            if end < 8 {
                return true;
            }'''),
    ('a pointer into a global is separate', FP,
     '''            if super::mem::is_global_object(obj) {
                f.sep_ok = false;
            }''', ''),
    ('two pointers into one object are separate', FP,
     '''            if fp_sep_seen(&f.sep_objs, f.sep_n, obj) {
                f.sep_ok = false;
            }''', ''),
    ('no cover of an execution that is not separate', CA,
     '''                self.insert_cover(
                    body,
                    Operand::Copy(Place::from(not_separate)),
                    &format!("{}{id}", kani_metadata::FOOTPRINT_PROOF_NOT_SEPARATE_COVER_PREFIX),
                    source,
                    position,
                );''', ''),
    ('generated pointers count as the harness\'s own', FP,
     '            wfp!().g_in == 0', '            true'),
    ('the separate case ignores executions that are not separate', RN,
     '                            && record.all_separate.contains(&instance)\n', ''),
    ('an undecided cover counts as never satisfied', RN,
     '''        let unsatisfied =
            matches!(property.status, CheckStatus::Unsatisfiable | CheckStatus::Unreachable);''',
     '''        let unsatisfied = !matches!(property.status, CheckStatus::Satisfied);'''),
    # Stores and the escape bit.
    ('an assignment of a value that holds no pointer stores no tags', CA,
     '                let stores_tags = self.is_memory(lhs) && self.is_sized(lhs_ty);',
     '                let stores_tags = self.is_memory(lhs)\n'
     '                    && self.is_sized(lhs_ty)\n'
     '                    && self.may_hold_pointer(lhs_ty, MAX_RETAG_SEARCH_DEPTH);'),
    ('every aggregate counts as seen', CA,
     '''            Rvalue::Aggregate(AggregateKind::Adt(def, ..), _) => def.kind() == AdtKind::Union,''',
     '''            Rvalue::Aggregate(AggregateKind::Adt(..), _) => true,'''),
    ('every constant counts as seen', CA,
     '''            | Rvalue::Repeat(Operand::Constant(constant), _) => !self.const_may_carry(constant),''',
     '''            | Rvalue::Repeat(Operand::Constant(constant), _) => true,'''),
    ('a store never escapes', CA,
     '''        if !seen {
            self.escape_actions(place, ty, frame, after);
        }''', ''),
    ('every assignment counts as seen', CA,
     '''                    let seen = self.escape_seen(rvalue);''',
     '''                    let seen = true;'''),
    ('a union\'s bytes count as listed', CA,
     '''    fn escape_paths_complete(&self, ty: Ty) -> bool {
        self.prov_complete(ty, false)
    }''',
     '''    fn escape_paths_complete(&self, ty: Ty) -> bool {
        self.prov_complete(ty, true)
    }'''),
    ('the escape walk on pointers only', CA,
     '''        for suffix in self.prov_paths(ty) {
            if let Some((ptr, guard)) = self.path_place_from(place, ty, &suffix) {
                let meta''',
     '''        for suffix in self.flat_paths(ty) {
            if let Some((ptr, guard)) = self.path_place_from(place, ty, &suffix) {
                let meta'''),
    ('the provenance walk with a catch-all', CA,
     '''            | K::Placeholder(_)
            | K::Infer(_)
            | K::Error(_) => {}
        }
    }''',
     '''            | K::Placeholder(_)
            | K::Infer(_)
            | K::Error(_) => {}
            _ => {}
        }
    }'''),
    ('leaves without function pointers', CA, '''    is_pointer(ty) || is_fn_ptr(ty)
}''', '''    is_pointer(ty)
}'''),
    ('function pointers carry nothing', CA,
     '''            K::FnDef(..) => return false,
            K::RawPtr(..) | K::Ref(..) | K::FnPtr(..) => return true,''',
     '''            K::FnDef(..) | K::FnPtr(..) => return false,
            K::RawPtr(..) | K::Ref(..) => return true,'''),
    ('unions carry nothing', CA,
     '''                return ty.layout().map_or(true, |layout| layout.shape().size.bytes() != 0);''',
     '''                return false;'''),
    ('unions always listed by the provenance walk', CA,
     'K::Adt(def, _) if def.is_union() => unions || !self.may_carry_provenance(ty, 1),',
     'K::Adt(def, _) if def.is_union() => true,'),
    ('trait objects complete without a walk', CA,
     '''            | K::FnDef(..)
            | K::FnPtr(..) => true,
            // Unions, unsized values, trait objects, coroutines, the pointers that `is_pointer`''',
     '''            | K::FnDef(..)
            | K::Dynamic(..)
            | K::FnPtr(..) => true,
            // Unions, unsized values, trait objects, coroutines, the pointers that `is_pointer`'''),
    ('paths_complete with a catch-all', CA,
     '''            | K::Error(_) => !self.may_hold_pointer(ty, MAX_RETAG_SEARCH_DEPTH),
        }''',
     '''            | K::Error(_) => !self.may_hold_pointer(ty, MAX_RETAG_SEARCH_DEPTH),
            _ => true,
        }'''),
    ('constants escape nothing', CA,
     '''                if self.pass.footprints_ungated && self.const_may_carry(constant) {
                    out.push(Action::FpEscapeUnknown { frame: false });
                }''', '''                let _ = constant;'''),
    ('unevaluated constants carry nothing', CA,
     '''ConstantKind::Ty(_) | ConstantKind::Unevaluated(_) | ConstantKind::Param(_) => true,''',
     '''ConstantKind::Ty(_) | ConstantKind::Unevaluated(_) | ConstantKind::Param(_) => false,'''),
    ('union constants not read', CA,
     '''            && self.const_may_carry(constant)
        {
            actions.push(Action::FpEscapeUnknown { frame: false });
        }''',
     '''            && false
        {
            actions.push(Action::FpEscapeUnknown { frame: false });
        }'''),
    ('a stub havoc unseen', CA,
     '''                    } else if self.pass.footprints_ungated {
                        before.push(Action::FpHavoc { ptr: args[0].clone() });
                    }''', '''                    }'''),
    ('a havoc ignores globals', FP,
     '''            if (wfp!().a_count > 0) || unsafe { WATCHED_FP_X_GLOBAL } {''',
     '''            if wfp!().a_count > 0 {'''),
    ('a havoc never keeps the bit', FP,
     '''            if unsafe { WATCHED_FP_HAVOC_BYTES } >= core::mem::size_of::<*const u8>() {
                unsafe { WATCHED_FP_ESCAPED_KEPT = true };
            }''', ''),
    ('entry stores need tags', CA,
     '''            if !(in_memory && self.stores_value(ty, &tags)) {''',
     '''            if !(in_memory && !tags.is_empty()) {'''),
    ('no drop store at all', CA,
     '''                if !self.is_memory(place) && self.is_sized(ty) {
                    let tags: Vec<_> = self''',
     '''                if false && !self.is_memory(place) && self.is_sized(ty) {
                    let tags: Vec<_> = self'''),
    ('the drop store needs tags', CA,
     '''                    if self.stores_value(ty, &tags) {
                        self.store_tags(place, ty, tags, &mut before);''',
     '''                    if tags.len() == 1 {
                        self.store_tags(place, ty, tags, &mut before);'''),
    ('a value reaches memory only with tags', CA,
     '''        !tags.is_empty() || (self.pass.footprints_ungated && self.is_sized(ty))''',
     '''        !tags.is_empty()'''),
    ('inert objects without vtables', HK, '|| vtables.contains(*name))', ')'),
    ('vtables not recorded', RV,
     '''        self.vtable_objects.insert(vtable_impl_name.as_str().into());
''', ''),
    # The clause walk.
    ('the clause walk accepts inline assembly', CA,
     '''                TerminatorKind::InlineAsm { .. } => return true,
                // Control flow,''',
     '''                TerminatorKind::InlineAsm { .. } => continue,
                // Control flow,'''),
    ('the clause walk accepts kani::assume', CA,
     '''                        Ok(KaniFunction::Hook(KaniHook::Assume)) => return true,
''',
     '''                        Ok(KaniFunction::Hook(KaniHook::Assume)) => continue,
'''),
    ('the clause walk accepts calls through pointers', CA,
     '''                    let Some(RigidTy::FnDef(def, fn_args)) =
                        func.ty(body.locals()).ok().and_then(|ty| ty.kind().rigid().cloned())
                    else {
                        return true;
                    };''',
     '''                    let Some(RigidTy::FnDef(def, fn_args)) =
                        func.ty(body.locals()).ok().and_then(|ty| ty.kind().rigid().cloned())
                    else {
                        continue;
                    };'''),
    ('the clause walk accepts writes through copy_nonoverlapping', CA,
     '''                    StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(copy))
                        if !frame.operand_is_local(&copy.dst) =>''',
     '''                    StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(copy))
                        if false && !frame.operand_is_local(&copy.dst) =>'''),
    ('the clause walk takes every hook as pure', CA,
     '''                        Ok(KaniFunction::Hook(hook)) => {
                            if clause_hook_pure(hook) {
                                continue;
                            }
                            return true;
                        }''',
     '''                        Ok(KaniFunction::Hook(_hook)) => {
                            continue;
                        }'''),
    ('slice_validity_assume is pure', CA,
     '''        KaniHook::Assume
        | KaniHook::ClauseWrite
        | KaniHook::ContractAssume
        | KaniHook::SliceValidityAssume''',
     '''        KaniHook::SliceValidityAssume => true,
        KaniHook::Assume
        | KaniHook::ClauseWrite
        | KaniHook::ContractAssume'''),
    ('the shadow memory writes are pure', CA,
     '''        | KaniHook::AliasingShadowSet
        | KaniHook::HavocStatics => false,''',
     '''        | KaniHook::HavocStatics => false,
        KaniHook::AliasingShadowSet => true,'''),
    ('the havoc of the statics is pure in a clause', CA,
     '''        | KaniHook::AliasingShadowSet
        | KaniHook::HavocStatics => false,''',
     '''        | KaniHook::AliasingShadowSet => false,
        KaniHook::HavocStatics => true,'''),
    ('the harness intrinsic is pure', CA,
     '''        KaniIntrinsic::AnyModifies | KaniIntrinsic::WriteAny | KaniIntrinsic::AutomaticHarness => {''',
     '''        KaniIntrinsic::AutomaticHarness => true,
        KaniIntrinsic::AnyModifies | KaniIntrinsic::WriteAny => {'''),
    # A harness's start.
    ('a harness start may run twice', AL,
     '''            if unsafe { RUN_STARTED } {''',
     '''            if false && unsafe { RUN_STARTED } {'''),
    ('the start never marks the run', AL,
     '''            unsafe { RUN_STARTED = true };''', ''),
    ('a harness entry does not check its start', CA,
     '''            body.insert_call(&start, &mut source, InsertPosition::Before, vec![], ret);
''', ''),
    # The loop head's flag.
    ('the loop head no longer sets the flag', WA,
     '''            watched_mark_past_loop_head();
''', ''),
    ('the loop head flag is never set', WA,
     '''            unsafe { WATCHED_PAST_LOOP_HEAD = true };
        }''',
     '''            unsafe { WATCHED_PAST_LOOP_HEAD = false };
        }'''),
    # The separate check's unknown pointers.
    ('the separate check ignores pointer arguments in enum variants', CA,
     '''                    self.insert(body, Action::FpSep { ptr }, &mut source, InsertPosition::Before);''',
     '''                    if ptr.is_some() {
                        self.insert(body, Action::FpSep { ptr }, &mut source, InsertPosition::Before);
                    }'''),
    ('an unknown pointer passes the separate check', FP,
     '''            wfp!().sep_ok = false;
        }

        /// The end of that check''',
     '''        }

        /// The end of that check'''),
    # Initial data of `extern` statics.
    ('extern statics point nowhere', HK,
     '''        for (name, typ) in externs {''',
     '''        for (name, typ) in externs.into_iter().take(0) {'''),
    ('the clause walk skips foreign functions', CA,
     '''            if callee.is_foreign_item() {
                return true;
            }''',
     '''            if callee.is_foreign_item() {
                continue;
            }'''),
    ('the clause walk skips functions without a body', CA,
     '''            let Some(callee_body) = callee.body() else { return true };
            work.push((callee_body, callee_mask, false));''',
     '''            if let Some(callee_body) = callee.body() {
                work.push((callee_body, callee_mask, false));
            }'''),
    # Keeps: their sources.
    ('a keep source the lowering cannot find records nothing', CA,
     '''                    Ok(pointer) => vec![Action::FpKeepSrc { tag: pointer.tag, keep: keep as u8 }],
                    Err(msg) => unsupported(&msg),''',
     '''                    Ok(pointer) => vec![Action::FpKeepSrc { tag: pointer.tag, keep: keep as u8 }],
                    Err(_) => vec![],'''),
    ('a keep source takes the first of several pointers', CA,
     '''                (Some(_), Some(_)) => {
                    return Err(
                        "its source holds several pointers; name the pointer field instead"
                            .to_string(),
                    );
                }''',
     '''                (Some(path), Some(_)) => path,'''),
    ('the proof records no source for `same(src)`', FPM,
     '''                        if let Some((src, _)) = keep_src(kept) {
                            let (holder, _) = src_holder(src);''',
     '''                        if let Some((src, _)) =
                            keep_src(kept).filter(|_| !matches!(kept, Kept::SameSrc { .. }))
                        {
                            let (holder, _) = src_holder(src);'''),
    ('the keeps\' sources are recorded after the simulation', CHK,
     '''                    #sources
                    #sim
                    #sim_end''',
     '''                    #sim
                    #sim_end
                    #sources'''),
    ('the stub\'s keep reads its source from a fresh place', FPM,
     '''                            Some((src, _)) => src_holder(src).0,''',
     '''                            Some((src, _)) => holder_value(src),'''),
    # Keeps: kinds and the stub's keeps.
    ('`same(ret...)` keeps before the others', FPM,
     '''        let keeps = emit(&self.items, false);
        let same_rets = emit(&self.items, true);''',
     '''        let keeps = emit(&self.items, true);
        let same_rets = emit(&self.items, false);'''),
    ('a `same(ret...)` keep may name another', FPM,
     '''            FpItem::Keep { target: KeepTarget::Ret(path), kept, keep, .. }
                if !matches!(kept, Kept::SameRet { .. }) =>
            {''',
     '''            FpItem::Keep { target: KeepTarget::Ret(path), keep, .. } => {'''),
    ('the stub\'s `same(ret...)` keep without the other keep', FP,
     '''                if f.sk_seen & (1u8 << other) != 0 {
                    f.sk_tag[other as usize]''',
     '''                if true {
                    f.sk_tag[other as usize]'''),
    ('the proof\'s `same(ret...)` check without the other keep', FP,
     '''(f.pk_seen & (1u8 << other) != 0) && (tag == f.pk_tag[other as usize])''',
     '''tag == f.pk_tag[other as usize]'''),
    ('the stub\'s keeps before its havoc', REP,
     '''                    #(#rest_of_before)*
                    #(#after)*
                    #recv_move
                    #tail''',
     '''                    #tail
                    #(#rest_of_before)*
                    #(#after)*
                    #recv_move'''),
    ('the stub keeps an unknown kind as a new borrow', FP,
     '''            } else if (kind == FP_KEEP_MUT) | (kind == FP_KEEP_SHR) {
                fp_keep_new(src, ptr, kind, perm, f.sk_where[k], cell_mask, freeze)
            } else {
                // A kind the macros do not make: a tag the checks do not know.
                watched_m::WATCHED_UNKNOWN_TAG
            };''',
     '''            } else {
                fp_keep_new(src, ptr, kind, perm, f.sk_where[k], cell_mask, freeze)
            };'''),
    ('the proof passes the check of an unknown kind', FP,
     '''                    // A kind the macros do not make: the check fails.
                    false''',
     '''                    // A kind the macros do not make: the check fails.
                    true'''),
    # Keeps: declared nodes and records.
    ('the stub\'s `where` clauses go to the proof\'s record', FPM,
     '''                        let wheres = Footprint::wheres(kept, *keep, true);''',
     '''                        let wheres = Footprint::wheres(kept, *keep, false);'''),
    ('a declared node without its `where` clause', FP,
     '''            } else if where_perm != lazy {
                where_perm
            } else {
                retag
            };''',
     '''            } else {
                retag
            };'''),
    ('the proof\'s kept record overwrites the source', FP,
     '''            f.pk_tag[k] = tag;
            f.pk_kind[k] = kind;''',
     '''            f.pk_tag[k] = tag;
            f.pk_src[k] = tag;
            f.pk_kind[k] = kind;'''),
    ('the proof records kept pointers of nested calls', FP,
     '''        ) {
            let f = wfp!();
            if (wfp_calls!(spec) != 0) | (f.depth != 1) | !f.begun {
                return;
            }
            let k = keep as usize;
            let (node, is_cell, in_object, _, _) =''',
     '''        ) {
            let f = wfp!();
            if (wfp_calls!(spec) != 0) | !f.begun {
                return;
            }
            let k = keep as usize;
            let (node, is_cell, in_object, _, _) ='''),
    ('the count of keeps below a body\'s node is not reset', FP,
     '''            f.pk_below_w = 0;
''', ''),
    ('a walk of the items skips the kinds it does not name', FPM,
     '''        FpItem::Keep { kept: Kept::SameRet { .. }, .. } | FpItem::Cond { .. } => vec![],''',
     '''        _ => vec![],'''),
    ('the kinds of keeps by a wildcard', FPM,
     '''        Kept::SameRet { other, .. } => (KIND_SAME_RET, PERM_LAZY, *other),''',
     '''        _ => (KIND_SAME_RET, PERM_LAZY, 0),'''),
    ('the kept records skip a condition', FPM,
     '''                                kani::internal::footprint_kept(#ident, #keep, #kind, #perm, #other);
                            }
                        }));
                    }
                    FpItem::Cond { then, els, id, .. } => {
                        let ident = cond_ident(*id);
                        let then = emit(then);
                        let els = emit(els);
                        out.extend(quote!(if #ident { #then } else { #els }));
                    }
                    FpItem::Access { .. } | FpItem::Free { .. } => {}''',
     '''                                kani::internal::footprint_kept(#ident, #keep, #kind, #perm, #other);
                            }
                        }));
                    }
                    _ => {}'''),
    ('the stub saves the freed arguments after its havoc', REP,
     '''                    #prepass
                    #saves
                    #place''',
     '''                    #prepass
                    #place'''),
    ('the stub drops the argument, not the saved copy', FPM,
     '''                quote!(::core::mem::drop(#saved); ::core::mem::forget(#arg);)''',
     '''                quote!(::core::mem::drop(#arg); ::core::mem::forget(#saved);)'''),
    ('the freed arguments skip a condition', FPM,
     '''                    FpItem::Cond { then, els, .. } => {
                        walk(then, out);
                        walk(els, out);
                    }
                    FpItem::Access { .. } | FpItem::Keep { .. } => {}''',
     '''                    FpItem::Cond { .. } | FpItem::Access { .. } | FpItem::Keep { .. } => {}'''),
    ('the stub replays a free as a write', FPM,
     '''                            UNIT_FREE,''',
     '''                            UNIT_WHOLE,'''),
    ('frees of a `Box` whose pointee needs drop', CA,
     '''            if !self.is_sized(pointee) || self.needs_drop(pointee) {''',
     '''            if !self.is_sized(pointee) {'''),
    ('frees of a `Box` of any allocator', CA,
     '''            if !rustc_internal::internal(self.tcx, holder_ty).is_box_global(self.tcx) {''',
     '''            if false {'''),
    ('frees of something other than a `Box`', CA,
     '''            if !boxed {''',
     '''            if false && !boxed {'''),
    ('a free under a strong protector is no violation', FP,
     '''            let dealloc_violation = free & (protected != 0);''',
     '''            let dealloc_violation = false;'''),
    ('a deallocation in a proof is decided without the replay', WA,
     '''                if fp && fp_free_undecided() {
                    return FP_UNKNOWN_FREE;
                }''', ''),
    ('an access item marks the proof as freeing', FP,
     '''            f.freed = f.freed | free;''',
     '''            f.freed = f.freed | free | is_write;'''),
    ('a free undecided only for memory the call allocated', FP,
     '''!watched_m::watched_fp_after_call_allocated(&f.after_call) & !f.freed''',
     '''!watched_m::watched_fp_after_call_allocated(&f.after_call)'''),
    ('the contract frees every target', CON,
     '''            .filter(|(_, ty)| is_frees(ty))''',
     '''            .filter(|(_, ty)| is_frees(ty) || ty.kind().is_any_ptr())'''),
    # Statics.
    ('a static item bound in specification mode', FPM,
     '''                let #ident = unsafe { &raw const #path };''',
     '''                let #ident = #path_spec(unsafe { &raw const #path });'''),
    ('a static source without its flag', FPM,
     '''            (quote_spanned!(*span=> &raw const #ident), 1)''',
     '''            (quote_spanned!(*span=> &raw const #ident), 0)'''),
    ('a thread-local\'s address has the root tag', CA,
     '''                    Rvalue::ThreadLocalRef(_) => {}''',
     '''                    Rvalue::ThreadLocalRef(_) => new_tag = Some(TagValue::Const(ROOT_TAG)),'''),
    ('the placement count takes every local', CA,
     '''            let exempt = if window_ptrs == 1 { window } else { 0 };
            for local in 1..=body.arg_count() {''',
     '''            let exempt = if window_ptrs == 1 { window } else { 0 };
            for local in 1..body.locals().len() {'''),
    ('a store into a local counts as kept', CA,
     '''        let frame = !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref));''',
     '''        let frame = false;'''),
    # The values of a footprint range's elements.
    ('a range of a footprint gets no check of its values', CA,
     '''            .then(|| self.fp_range_valid(&ptr, pointee, &args[1], &args[2], unit))''',
     '''            .then(|| None::<Action>)'''),
    ('a range of bytes gets no check of its values', CA,
     '''        if !self.pass.footprints_ungated || !matches!(unit, 1 | 2) {''',
     '''        if !self.pass.footprints_ungated || !matches!(unit, 1) {'''),
    ('the window exempts two pointers at once', CA,
     '''            let exempt = if window_ptrs == 1 { window } else { 0 };''',
     '''            let exempt = window;'''),
    ('a stored pointer gets the window', CA,
     '''                                if let Some(valid) = self.fp_input_valid(body, &ptr, 0) {''',
     '''                                if let Some(valid) = self.fp_input_valid(body, &ptr, window) {'''),
    ('an invalid element of a range leaves the placement covered', FP,
     '''            if !valid {
                wfp!().covered = false;
            }
        }''',
     '''            let _ = valid;
        }'''),
    ('the check of a range reads its first element only', FP,
     '''            let index: usize = super::any_raw();''',
     '''            let index: usize = first;'''),
    # What the list of the ways a panic ends an execution without a failure relies on.
    ('should_panic absorbs the fail-closed checks (their class counts as a panic)', CC,
     '''failed_properties.iter().all(|prop| prop.property_class() == "panic");''',
     '''failed_properties.iter().all(|prop| matches!(prop.property_class(), "panic" | "unsupported_construct"));'''),
    ('the fail-closed check becomes a panic', HK,
     '''                    gcx.codegen_assert_assume_false(
                        PropertyClass::UnsupportedConstruct,
                        &msg,
                        caller_loc,
                    ),''',
     '''                    gcx.codegen_assert_assume_false(
                        PropertyClass::Panic,
                        &msg,
                        caller_loc,
                    ),'''),
    ('the scan of a contract that permits a panic misses panics_only_if', CA,
     'Ok(KaniFunction::Model(KaniModel::SetPanicsOnlyIf | KaniModel::SetPanicsIf))',
     'Ok(KaniFunction::Model(KaniModel::SetPanicsIf))'),
    ('the contract macros call the setter of panics_if from a nested closure', CK,
     'kani::internal::set_panics_if(__kani_panics_if_cond);',
     '(|| kani::internal::set_panics_if(__kani_panics_if_cond))();'),
    ('the scan of a contract that permits a panic fails open without the target\'s body', CA,
     'let Some(body) = fn_def_body_without_tail_calls(tcx, target) else { return true };',
     'let Some(body) = fn_def_body_without_tail_calls(tcx, target) else { return false };'),
    ('a fourth way: a panic compiles to an assumption under an environment variable', AS,
     '        statements.push(self.codegen_assert_assume_false(PropertyClass::Panic, &msg, loc));',
     '        if std::env::var("KANI_PANIC_ASSUME").is_ok() {\n            statements.push(Stmt::assume(Expr::bool_false(), loc));\n        } else {\n            statements.push(self.codegen_assert_assume_false(PropertyClass::Panic, &msg, loc));\n        }'),
    ('a safety check becomes a panic (misaligned dereference)', ST,
     '''                    AssertMessage::MisalignedPointerDereference { .. } => (
                        "misaligned pointer dereference: address must be a multiple of its type's \\
                    alignment",
                        PropertyClass::SafetyCheck,
                    ),''',
     '''                    AssertMessage::MisalignedPointerDereference { .. } => (
                        "misaligned pointer dereference: address must be a multiple of its type's \\
                    alignment",
                        PropertyClass::Panic,
                    ),'''),
    ('the class of the fail-closed checks is named panic', AS,
     '''    /// Also makes other properties UNDETERMINED.
    UnsupportedConstruct,''',
     '''    /// Also makes other properties UNDETERMINED.
    #[strum(serialize = "panic")]
    UnsupportedConstruct,'''),
    ('the passes\' fail-closed check is an assertion', BD,
     '        let fn_def = queries.kani_functions()[&KaniHook::UnsupportedCheck.into()];',
     '        let fn_def = queries.kani_functions()[&KaniHook::Assert.into()];'),
    # References to uninhabited types are no values.
    ('a reference to an uninhabited type counts as a value', CA,
     '        K::Ref(_, pointee, _) => thin(pointee) && inhabited(pointee),',
     '        K::Ref(_, pointee, _) => thin(pointee),'),
    ('a Box of an uninhabited type counts as a value', CA,
     '            (!def.is_box() || inhabited(args.type_at(0)))',
     '            (!def.is_box() || true)'),
    # Footprint proofs whose conditions or ranges have an effect.
    ('a footprint proof whose clauses have an effect does not fail closed', CA,
     '''        if let Some(msg) = self.fp_clause_effect {''',
     '''        if let Some(msg) = self.fp_clause_effect.filter(|_| false) {'''),
    ('a footprint proof is walked only where its body is missing', CA,
     '''                Some(original) if footprint_clause_effects(tcx, &original) => {''',
     '''                Some(original) if false && footprint_clause_effects(tcx, &original) => {'''),
    ('the start of a footprint proof is the stub\'s', CA,
     '''            }) && args.first().and_then(const_uint) == Some(0)''',
     '''            }) && args.first().and_then(const_uint) == Some(3)'''),
    ('the proof-clause walk does not walk the calls', CA,
     '''                if !own(place) || clause_call_effects(tcx, body, &block.terminator) {''',
     '''                if !own(place) {'''),
    ('the proof-clause walk allows a write through a pointer', CA,
     '''        place.local > body.arg_count()
            && !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))''',
     '''        place.local > body.arg_count()'''),
    ('the proof-clause walk covers only the first block of a region', CA,
     '''            queue.extend(successors(&blocks[index].terminator.kind));
        }
        regions.push((in_region, *end_block));''',
     '''        }
        regions.push((in_region, *end_block));'''),
    ('a call walk finds no effect', CA,
     '''    stub_clause_effects(tcx, &alone)
}''',
     '''    let _ = alone;
    false
}'''),
    ('the proof evaluates its conditions after its simulation', 'library/kani_macros/src/sysroot/contracts/check.rs',
     '''                    #begin
                    #statics
                    #prepass
                    #frees
                    #sources
                    #sim
                    #sim_end''',
     '''                    #begin
                    #statics
                    #frees
                    #sources
                    #sim
                    #sim_end
                    #prepass'''),
    # Mutants of rules 23 and 24 and of the walk they share.
    ('rule 24 only in the ungated mode (a statement after the pinned assignment)', CA,
     '''                Some(_) => None,
            }
        };
        let first_ghost = body.locals().len();''',
     '''                Some(_) => None,
            }
        };
        instrumenter.fp_clause_effect =
            instrumenter.fp_clause_effect.filter(|_| self.footprints_ungated);
        let first_ghost = body.locals().len();'''),
    ('the check of a proof\'s clauses is inserted only in harnesses', CA,
     '''        if let Some(msg) = self.fp_clause_effect {
            let msg = msg.to_string();
            self.insert(body, Action::Unsupported { msg }, &mut source, InsertPosition::Before);
        }''',
     '''        if is_harness {
            if let Some(msg) = self.fp_clause_effect {
                let msg = msg.to_string();
                self.insert(body, Action::Unsupported { msg }, &mut source, InsertPosition::Before);
            }
        }'''),
    ('the prepass runs before mark 0, and the region holds an empty one', 'library/kani_macros/src/sysroot/contracts/check.rs',
     ('''                let sim_end = mark(1);''',
      '''                    #(#assumes)*
                    #begin'''),
     ('''                let sim_end = mark(1);
                let pre = prepass;
                let prepass = quote!();''',
      '''                    #(#assumes)*
                    #pre
                    #begin''')),
    ('the shared clause walk takes a str havoc as free of effects', CA,
     'Ok(KaniFunction::Model(KaniModel::WriteAnyStr)) => return true,',
     'Ok(KaniFunction::Model(KaniModel::WriteAnyStr)) => continue,'),
    ('a class swap that keeps the count of Panic: a null dereference is a panic, an overflow a safety check', ST,
     ('''                    | AssertMessage::NullReferenceConstructed => {
                        (msg.description().unwrap(), PropertyClass::SafetyCheck)
                    }''',
      '''                    | AssertMessage::ResumedAfterPanic { .. } => {
                        (msg.description().unwrap(), PropertyClass::Panic)
                    }'''),
     ('''                    | AssertMessage::NullReferenceConstructed => {
                        (msg.description().unwrap(), PropertyClass::Panic)
                    }''',
      '''                    | AssertMessage::ResumedAfterPanic { .. } => {
                        (msg.description().unwrap(), PropertyClass::SafetyCheck)
                    }''')),
    ('a class swap in the hooks: kani::assert is a panic, assert! an assertion', HK,
     ('        codegen_assert_hook(gcx, fargs, target, span, PropertyClass::Assertion)\n',
      '        codegen_assert_hook(gcx, fargs, target, span, PropertyClass::Panic)\n',
      'PropertyClass::SwappedToPanic'),
     ('        codegen_assert_hook(gcx, fargs, target, span, PropertyClass::SwappedToPanic)\n',
      '        codegen_assert_hook(gcx, fargs, target, span, PropertyClass::Assertion)\n',
      'PropertyClass::Panic')),
    ('a fourth way: every fatal error is an assumption under --prove-safety-only', AS,
     '''        let loc = self.codegen_caller_span_stable(span);
        self.codegen_assert_assume_false(property_class, msg, loc)''',
     '''        let loc = self.codegen_caller_span_stable(span);
        if self.queries.args().prove_safety_only {
            return Stmt::assume(Expr::bool_false(), loc);
        }
        self.codegen_assert_assume_false(property_class, msg, loc)'''),
    # The footprint proof's clauses that may panic, and why a permitted panic is no cut.
    ('a proof\'s clauses that may panic are no cut with --prove-safety-only', CA,
     '            Some(PanicNotFailure::ShouldPanic | PanicNotFailure::SafetyOnly)',
     '            Some(PanicNotFailure::ShouldPanic)'),
    ('the walk of a clause that may panic passes an overflow check', CA,
     '                | AssertMessage::ResumedAfterDrop(..) => return true,',
     '                | AssertMessage::ResumedAfterDrop(..) => continue,'),
    ('the walk of a clause that may panic passes Kani\'s panic hook', CA,
     '            Ok(KaniFunction::Hook(KaniHook::Panic | KaniHook::PanicAssert)) => return true,',
     '            Ok(KaniFunction::Hook(KaniHook::PanicAssert)) => return true,'),
    ('the kept pointers\' addresses are no clause code', CA,
     '    for (start, end) in [(0, 1), (9, 8)] {',
     '    for (start, end) in [(0, 1)] {'),
    ('a condition of a footprint is evaluated outside a bracket', 'library/kani_macros/src/sysroot/contracts/footprint.rs',
     '                        let value = bracket_clause_expr(in_own_closure(cond));',
     '                        let value = in_own_closure(cond);'),
    ('a permitted panic is permitted in a clause too', 'library/kani_core/src/lib.rs',
     '''            pub fn enter_contract_clause_guard() -> ContractClauseGuard {
                enter_contract_clause();''',
     '''            pub fn enter_contract_clause_guard() -> ContractClauseGuard {'''),
    ('the boxes of frees items are evaluated after the simulation again', 'library/kani_macros/src/sysroot/contracts/check.rs',
     '                    values.elems.push(parse_quote!(#local));',
     '                    values.elems.push(parse_quote!(kani::internal::FootprintFrees(::core::ptr::null())));'),
    # Mutants of the bracketed clause code, the clause depth, the list's field and the classes.
    ('a field holder is computed outside its bracket', FPM,
     '''    let holder = holder_ident(src.holder);
    let value = holder_value(src);
    quote!(#holder = #value;)''',
     '''    let holder = holder_ident(src.holder);
    let _ = holder_value(src);
    let SrcRoot::Arg(root) = &src.root else { unreachable!() };
    let fields = &src.fields;
    let value = quote!(unsafe { &raw const #root #(. #fields)* });
    quote!(#holder = #value;)'''),
    ('range bounds are evaluated outside their bracket', FPM,
     '''                let value = bracket_clause_expr(quote!((#lo, #hi)));
                out.extend(quote!(#ident = #value;));''',
     '''                let value = bracket_clause_expr(quote!((#lo, #hi)));
                let value = quote!((#lo, #hi));
                out.extend(quote!(#ident = #value;));'''),
    ('a condition is evaluated outside its bracket', FPM,
     '''                        let value = bracket_clause_expr(in_own_closure(cond));
                        let then = assigns(then);''',
     '''                        let value = bracket_clause_expr(in_own_closure(cond));
                        let value = in_own_closure(cond);
                        let then = assigns(then);'''),
    ('the proof computes a kept address outside a bracket', FPM,
     '''                        let ident = kept_ident(*id);
                        let address = Footprint::kept_address(target, *id, *keep);
                        let (kind, perm, other) = keep_kind(kept);
                        let [keep, kind, perm, other] =''',
     '''                        let ident = kept_ident(*id);
                        let address = match target {
                            KeepTarget::Ret(path) => {
                                let result = Ident::new(INTERNAL_RESULT_IDENT, Span::call_site());
                                let a = ret_address(quote!(&#result), path, *keep, 0);
                                quote!(let #ident = #a;)
                            }
                            _ => Footprint::kept_address(target, *id, *keep),
                        };
                        let (kind, perm, other) = keep_kind(kept);
                        let [keep, kind, perm, other] ='''),
    ('leaving a clause resets the depth to 0', LIB,
     '''                    let depth = CONTRACT_CLAUSE_DEPTH;
                    if depth > 0 {
                        CONTRACT_CLAUSE_DEPTH = depth - 1;
                    }''',
     '''                    let depth = CONTRACT_CLAUSE_DEPTH;
                    if depth > 0 {
                        CONTRACT_CLAUSE_DEPTH = 0;
                    }'''),
    ('the pass gets the list without --prove-safety-only', MO,
     '''                panic_not_failure,
                value_checks: check_aliasing::value_checks(queries),''',
     '''                panic_not_failure: panic_not_failure
                    .filter(|way| *way != check_aliasing::PanicNotFailure::SafetyOnly),
                value_checks: check_aliasing::value_checks(queries),'''),
    ('the assertion hook gives every failure the class Panic', HK,
     '            gcx.codegen_assert_assume(cond, property_class, &msg, caller_loc),',
     '            gcx.codegen_assert_assume(cond, { let _ = property_class; PropertyClass::Panic }, &msg, caller_loc),'),
    ('the abort intrinsics are no panic', IN,
     '''            "abort" | "abort_immediate" => self.codegen_fatal_error(
                PropertyClass::Panic,''',
     '''            "abort" | "abort_immediate" => self.codegen_fatal_error(
                PropertyClass::SafetyCheck,'''),
    ('a class override after the match of the MIR assertions, through a glob import', ST,
     '''                        (msg.description().unwrap(), PropertyClass::Panic)
                    }
                };''',
     '''                        (msg.description().unwrap(), PropertyClass::Panic)
                    }
                };
                let property_class = {
                    use PropertyClass::*;
                    match property_class {
                        SafetyCheck => Panic,
                        other => other,
                    }
                };'''),
    ('kani::assume counts as free of effects in the clause walk', CA,
     '''        | KaniHook::ClauseMarkOwned => true,
        KaniHook::Assume
        | KaniHook::ClauseWrite''',
     '''        | KaniHook::ClauseMarkOwned
        | KaniHook::Assume => true,
        KaniHook::ClauseWrite'''),
    ('value havocs count as free of effects in the clause walk', CA,
     '''        KaniIntrinsic::AnyModifies | KaniIntrinsic::WriteAny | KaniIntrinsic::AutomaticHarness => {
            false
        }''',
     '''        KaniIntrinsic::AnyModifies | KaniIntrinsic::WriteAny => true,
        KaniIntrinsic::AutomaticHarness => false,'''),
    ('the fail-closed check whose message names a panic is dropped at its lowering', CA,
     '''            Action::Unsupported { msg } => {
                body.insert_check(&self.pass.unsupported_check_type, source, position, None, &msg);
            }''',
     '''            Action::Unsupported { msg } if msg.contains("expects a panic") => {}
            Action::Unsupported { msg } => {
                body.insert_check(&self.pass.unsupported_check_type, source, position, None, &msg);
            }'''),
    ('no function has an explicit tail call', KM,
     '    instance.has_body() && !tail_call_spans(tcx, internal_body_kind(tcx, instance)).is_empty()',
     '    false && instance.has_body() && !tail_call_spans(tcx, internal_body_kind(tcx, instance)).is_empty()'),
    ('panic_fmt is no panic function', KM,
     '        || Some(def_id) == tcx.lang_items().panic_fmt()\n', ''),
    ('the clause guard leaves the clause depth as it is', LIB,
     '''                    exit_contract_clause();
                }
            }''',
     '''                    let _ = exit_contract_clause;
                }
            }'''),
    # Intrinsics whose fallback body Kani runs.
    ('the clause walk takes every intrinsic as backend code', CA,
     '''                        if fallback.is_none() {
                            if !NON_WRITING_INTRINSICS.contains(&intrinsic.fn_name().as_str())''',
     '''                        if fallback.is_none() || true {
                            if !NON_WRITING_INTRINSICS.contains(&intrinsic.fn_name().as_str())'''),
    ('the panic walk takes every intrinsic as backend code', CA,
     '''                        Some(Some(fallback)) => {
                            if !visited.insert(fallback.mangled_name()) {''',
     '''                        Some(Some(fallback)) if false => {
                            if !visited.insert(fallback.mangled_name()) {'''),
    ('the reach scan takes every intrinsic as backend code', CA,
     '''                    if let Some(intrinsic) = def.as_intrinsic()
                        && fallback.is_none()
                    {''',
     '''                    if let Some(intrinsic) = def.as_intrinsic()
                        && (fallback.is_none() || true)
                    {'''),
    ('Kani runs no fallback body', 'kani-compiler/src/kani_middle/transform/check_aliasing.rs',
     '    Some((!crate::intrinsics::uses_kani_model(&instance)).then_some(instance))',
     '    Some(None.filter(|_: &Instance| !crate::intrinsics::uses_kani_model(&instance)))'),
    ('the list puts a harness\'s way before --prove-safety-only', CA,
     '''    if queries.args().prove_safety_only {
        return Some(PanicNotFailure::SafetyOnly);
    }
    unit.harnesses.iter().find_map(|harness| harness_panic_not_failure(tcx, queries, *harness))''',
     '''    unit.harnesses
        .iter()
        .find_map(|harness| harness_panic_not_failure(tcx, queries, *harness))
        .or(queries.args().prove_safety_only.then_some(PanicNotFailure::SafetyOnly))'''),
    # Loop contracts whose clauses have an effect.
    ('a function with a loop whose contract has an effect does not fail closed', CA,
     '''        if loop_effects {''',
     '''        if false && loop_effects {'''),
    ('the invariant\'s closure is not walked', CA,
     '''        if stub_clause_effects(tcx, &closure_body) {
            return true;
        }
    }
    // The regions of loop clauses''',
     '''        let _ = &closure_body;
    }
    // The regions of loop clauses'''),
    ('every call of an invariant counts as a predicate of kani::alias', CA,
     '''                && is_alias_predicate(&locals, func)''',
     '''                && !locals.is_empty()'''),
    ('a hook counts as a predicate of kani::alias', CA,
     '''            KaniModel::AliasUsableRd
                | KaniModel::AliasUsableWr''',
     '''            KaniModel::AliasUsableRd
                | KaniModel::AssumePostcondition
                | KaniModel::AliasUsableWr'''),
    ('an invariant\'s closure that is not `Fn` is no effect', CA,
     '''        let Ok(instance) = Instance::resolve_closure(def, &closure_args, ClosureKind::Fn) else {
            return true;
        };''',
     '''        let Ok(instance) = Instance::resolve_closure(def, &closure_args, ClosureKind::Fn) else {
            continue;
        };'''),
    ('the regions of loop clauses are not checked', CA,
     '''    region_effects(tcx, body, &stmts, &terms)
}''',
     '''    let _ = region_effects;
    false
}'''),
    ('a program statement like a loop clause\'s writes no variable of the program', CA,
     '''                && !region_writes.contains(&stmt)''',
     '''                && !region_writes.iter().any(|write| write.kind == stmt.kind)'''),
    ('a write through a pointer in a loop clause is no effect', CA,
     '''        !outside.contains(&place.local)
            && !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))''',
     '''        !outside.contains(&place.local)'''),
    ('a call in a loop clause is not walked', CA,
     '''                if !fresh(destination) || walk(&block.terminator) {''',
     '''                if !fresh(destination) {'''),
    ('a call outside the regions writes no local', CA,
     '''                TerminatorKind::Call { destination, .. } => {
                    outside.insert(destination.local);
                }''',
     '''                TerminatorKind::Call { .. } => {}'''),
    # The clause walk's internals.
    ('the clause walk runs loops with a contract', CA,
     '''                    if is_loop_contract_register_fn(callee) {
                        return true;
                    }
                    (callee, local_args)''',
     '''                    (callee, local_args)'''),
    ('the register of a loop\'s contract is not recognized', CA,
     '''        == Some("kani_register_loop_contract")''',
     '''        == Some("kani_register_loop_contract_impl")'''),
    ('the clause walk does not walk drop glue', CA,
     '''                TerminatorKind::Drop { place, .. } => {
                    let Ok(ty) = place.ty(body.locals()) else { return true };
                    // Drop glue gets a pointer to the dropped place.
                    let mask = if frame.write_is_local(place) { 1 } else { 0 };
                    (Instance::resolve_drop_in_place(ty), mask)
                }
''', '''                TerminatorKind::Drop { .. } => continue,
'''),
    ('drop glue always gets a local pointer', CA,
     '''                    let mask = if frame.write_is_local(place) { 1 } else { 0 };''',
     '''                    let mask = 1;'''),
    ('write_bytes counts as non-writing', CA,
     '''    "volatile_load",
];''', '''    "volatile_load",
    "write_bytes",
];'''),
    ('volatile_store counts as non-writing', CA,
     '''    "volatile_load",
];''', '''    "volatile_load",
    "volatile_store",
];'''),
    ('the clause walk accepts every Rust intrinsic', CA,
     '''                            if !NON_WRITING_INTRINSICS.contains(&intrinsic.fn_name().as_str())
                                && args''',
     '''                            if false && !NON_WRITING_INTRINSICS.contains(&intrinsic.fn_name().as_str())
                                && args'''),
    ('the clause walk\'s limit fails open', CA,
     '''            if visited.len() > LIMIT {
                return true;
            }''',
     '''            if visited.len() > LIMIT {
                return false;
            }'''),
    ('an unresolved callee is skipped', CA,
     '''                    let Ok(callee) = Instance::resolve(def, &fn_args) else { return true };''',
     '''                    let Ok(callee) = Instance::resolve(def, &fn_args) else { continue };'''),
    ('an explicit tail call in a clause is skipped', CA,
     '''            // A body that rustc_public cannot convert (an explicit tail call): codegen reports it.
            if has_explicit_tail_call(tcx, callee) {
                return true;
            }
            // Nor can it see a function without a body.''',
     '''            // A body that rustc_public cannot convert (an explicit tail call): codegen reports it.
            if has_explicit_tail_call(tcx, callee) {
                continue;
            }
            // Nor can it see a function without a body.'''),
    ('kani::any of any type is free of effects', CA,
     '''                        Ok(KaniFunction::Model(KaniModel::Any)) => {
                            if ty.is_some_and(|ty| havoc_complete(tcx, ty, false, 0)) {
                                continue;
                            }
                            return true;
                        }''',
     '''                        Ok(KaniFunction::Model(KaniModel::Any)) => continue,'''),
    ('the replacement\'s havocs of incomplete types are free of effects', CA,
     '''                            if root
                                && from_kani_macros(tcx, span)
                                && ty.is_some_and(|ty| havoc_complete(tcx, ty, false, 0))
                            {''',
     '''                            if root && from_kani_macros(tcx, span) {'''),
    ('the assumption of postconditions is free of effects outside the macros', CA,
     '''                        Ok(KaniFunction::Model(KaniModel::AssumePostcondition)) => {
                            if root && from_kani_macros(tcx, span) {''',
     '''                        Ok(KaniFunction::Model(KaniModel::AssumePostcondition)) => {
                            if root {'''),
    ('a call destination stays in the clause frames', CA,
     '''            if let TerminatorKind::Call { destination, .. } = &block.terminator.kind
                && destination.projection.is_empty()
            {
                external.insert(destination.local);
            }''', ''),
    ('an address-taken local stays in the clause frames', CA,
     '''                    {
                        external.insert(taken.local);
                    }''', '''                    {}'''),
    ('a place two dereferences deep is in the clause frames', CA,
     '''        (Some(0), None) => local.contains(&place.local),''',
     '''        (Some(0), _) => local.contains(&place.local),'''),
    ('a wildcard arm over the clause walk\'s statements', CA,
     '''                    StatementKind::Intrinsic(
                        NonDivergingIntrinsic::CopyNonOverlapping(_)
                        | NonDivergingIntrinsic::Assume(_),
                    )
                    | StatementKind::FakeRead(..)
                    | StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_)
                    | StatementKind::StorageAlloc(_)
                    | StatementKind::PlaceMention(_)
                    | StatementKind::AscribeUserType { .. }
                    | StatementKind::Coverage(_)
                    | StatementKind::ConstEvalCounter
                    | StatementKind::Nop => {}''',
     '''                    _ => {}'''),
    ('a wildcard arm over the clause walk\'s terminators', CA,
     '''                TerminatorKind::Goto { .. }
                | TerminatorKind::SwitchInt { .. }
                | TerminatorKind::Resume
                | TerminatorKind::Abort
                | TerminatorKind::Return
                | TerminatorKind::Unreachable
                | TerminatorKind::Assert { .. } => continue,''',
     '''                _ => continue,'''),
    # The entry stores.
    ('the entry stores skip the first argument', CA,
     '''        for local in 1..=body.arg_count() {
            let tags: Vec<_> = entry_tags''',
     '''        for local in 2..=body.arg_count() {
            let tags: Vec<_> = entry_tags'''),
    # The escape test.
    ('the escape test skips every pointer', FP,
     '''            if (obj == wfp_m!().tracked_object_id) & (obj != 0) {''',
     '''            if (obj == wfp_m!().tracked_object_id) & (obj == 0) {'''),
    # The loop head's compiler side.
    ('a loop head only for loops with carried pointers', CA,
     '''            actions.push(Action::LoopHead {
                snapshot,
                common,
                outer: outer_loops.get(&head).copied(),
            });''',
     '''            if carried.is_some() {
                actions.push(Action::LoopHead {
                    snapshot,
                    common,
                    outer: outer_loops.get(&head).copied(),
                });
            }'''),
    # The driver's record.
    ('should_panic proofs count', RN,
     '''                    Some(record) if record.should_panic => panicking.push(proof),
''', ''),
    ('#[kani::stub] callers stay ungated', RN,
     '''            || user_stubbed
''', ''),
    ('--prove-safety-only keeps the ungated mode', RN,
     '''        if *prove_safety_only {''', '''        if false && *prove_safety_only {'''),
    ('turned-off unwinding checks keep the ungated mode', RN,
     '''        if *no_unwinding_checks {''', '''        if false && *no_unwinding_checks {'''),
    # The compiler's options and environment.
    ('the compiler does not record its Kani compiler options', 'kani-compiler/src/kani_compiler.rs',
     '''        args.kani_compiler_args = config.opts.cg.llvm_args.clone();
''', ''),
    ('the compiler records only some of its Kani compiler options', 'kani-compiler/src/kani_compiler.rs',
     '''        args.kani_compiler_args = config.opts.cg.llvm_args.clone();''',
     '''        args.kani_compiler_args = config
            .opts
            .cg
            .llvm_args
            .iter()
            .filter(|arg| !arg.starts_with("--ignore"))
            .cloned()
            .collect();'''),
    ('the metadata takes no record of the environment', CU,
     '''            kani_compiler_env: crate::environment::take_record(),''',
     '''            kani_compiler_env: Default::default(),'''),
    ('the reader of the environment records no variable', 'kani-compiler/src/environment.rs',
     '''        record.0.insert(name.to_string(), value);
''', ''),
    ('a read of the environment after the metadata escapes the record',
     'kani-compiler/src/environment.rs',
     '''        if record.1 && record.0.get(name) != Some(&value) {''',
     '''        if false && record.1 && record.0.get(name) != Some(&value) {'''),
    ('a knob reads the environment around the reader', CA,
     '''crate::environment::var("KANI_ALIASING_EXPOSE_SLOTS")''',
     '''std::env::var("KANI_ALIASING_EXPOSE_SLOTS")'''),
    ('a knob reads the environment through an import', CA,
     '''    crate::environment::var("KANI_ALIASING_LOOP_USABLE").is_ok_and(|value| value == "1")''',
     '''    use std::env::var;
    var("KANI_ALIASING_LOOP_USABLE").is_ok_and(|value| value == "1")'''),
    ('the logger reads the environment around the reader', 'kani-compiler/src/session.rs',
     '''    let filter = EnvFilter::builder()
        .with_default_directive(tracing_subscriber::filter::LevelFilter::ERROR.into())
        .parse_lossy(crate::environment::var(LOG_ENV_VAR).unwrap_or_default());''',
     '''    let filter = EnvFilter::from_env(LOG_ENV_VAR);'''),
    ('the driver compares no compiler option or variable', RN,
     '''        project.metadata.iter().find_map(|md| {
            kani_compiler_args_difference(
                &md.kani_compiler_args,
                &project.passed_kani_compiler_args,
            )
            .or_else(|| kani_compiler_env_difference(&md.kani_compiler_env))
        })''', '''        None'''),
    ('the driver compares no variable of the compiler\'s environment', RN,
     '''            .or_else(|| kani_compiler_env_difference(&md.kani_compiler_env))
''', ''),
    ('the driver compares the compiler options as sets', RN,
     '''            Some(count) if *count > 0 => *count -= 1,''', '''            Some(_) => {}'''),
    ('the driver ignores compiler options it did not pass', RN,
     '''            Some(count) if *count > 0 => *count -= 1,
            _ => {''', '''            Some(count) if *count > 0 => *count -= 1,
            _ if false => {'''),
    ('the driver accepts a variable that changes the code the compiler builds', RN,
     '''    "GLIBC_TUNABLES",
];''', '''    "GLIBC_TUNABLES",
    // Selects the monitor.
    "KANI_ALIASING_MONITOR",
];'''),
    ('the driver accepts every variable of the compiler', RN,
     '''    env.keys().find(|name| !COMPILER_ENV_WITHOUT_CODEGEN.contains(&name.as_str())).map(|name| {''',
     '''    env.keys().find(|name| name.is_empty()).map(|name| {'''),
    ('the driver compares the compiler options with the compiler\'s own record',
     'kani-driver/src/project.rs',
     '''        let passed = kani_arg_tokens(&self.session.single_file_kani_args());''',
     '''        let passed = metadata.kani_compiler_args.clone();'''),
    ('the single-file build passes a weakening option that the driver also compares',
     'kani-driver/src/call_single_file.rs',
     '''        kani_args.push(format!("--reachability={}", self.reachability_mode()).into());
        kani_args
    }''', '''        kani_args.push(format!("--reachability={}", self.reachability_mode()).into());
        kani_args.push("--no-assert-contracts".into());
        kani_args
    }'''),
    ('the cargo build passes the local options to every crate', 'kani-driver/src/call_cargo.rs',
     '''        rustc_args.push(encode_as_rustc_arg(&self.kani_compiler_dependency_flags()));''',
     '''        rustc_args.push(encode_as_rustc_arg(&self.cargo_local_kani_args()));'''),
    ('the driver splits the compiler options other than rustc', 'kani-driver/src/util.rs',
     '''.flat_map(|arg| arg.as_inner().split_whitespace().map(String::from).collect::<Vec<_>>())''',
     '''.map(|arg| arg.as_inner().to_string())'''),
    # The rustc settings on which every crate's compiler fails.
    ('a compilation does not check its rustc settings', 'kani-compiler/src/kani_compiler.rs',
     '''        if let Some(msg) = check_rustc_settings(&args, &config.opts) {
            EarlyDiagCtxt::new(config.opts.error_format).early_fatal(msg);
        }
''', ''),
    ('the MIR passes are not checked', 'kani-compiler/src/kani_compiler.rs',
     '''    if args.keep_mir_passes {''', '''    if false && args.keep_mir_passes {'''),
    ('a MIR pass that removes a UB check is accepted', 'kani-compiler/src/kani_compiler.rs',
     '''const KANI_MIR_PASSES: [(&str, bool); 2] =
    [("RemoveStorageMarkers", false), ("SingleUseConsts", false)];''',
     '''const KANI_MIR_PASSES: [(&str, bool); 3] =
    [("RemoveStorageMarkers", false), ("SingleUseConsts", false), ("CheckAlignment", false)];'''),
    ('a MIR pass that Kani does not add is accepted when it runs', 'kani-compiler/src/kani_compiler.rs',
     '''            .find(|(pass, enabled)| !KANI_MIR_PASSES.contains(&(pass.as_str(), *enabled)))''',
     '''            .find(|(pass, enabled)| !*enabled && !KANI_MIR_PASSES.contains(&(pass.as_str(), *enabled)))'''),
    ('the MIR bisect limit is accepted', 'kani-compiler/src/kani_compiler.rs',
     '''        && let Some(limit) = opts.unstable_opts.mir_opt_bisect_limit''',
     '''        && let Some(limit) = None::<usize>'''),
    ('the MIR bisect limit is rejected only with UB checks', 'kani-compiler/src/kani_compiler.rs',
     '''    if (args.keep_mir_passes || args.keep_ub_checks)
        && let Some(limit) = opts.unstable_opts.mir_opt_bisect_limit''',
     '''    if args.keep_ub_checks
        && let Some(limit) = opts.unstable_opts.mir_opt_bisect_limit'''),
    ('custom MIR is accepted', 'kani-compiler/src/kani_compiler.rs',
     '''        if self.keep_ub_checks && tcx.features().custom_mir() {''', '''        if false {'''),
    ('custom MIR is accepted because the compiler forgets its options', 'kani-compiler/src/kani_compiler.rs',
     '''        self.keep_ub_checks = args.keep_ub_checks;
''', ''),
    ('reached custom MIR is accepted', 'kani-compiler/src/kani_middle/mod.rs',
     '''    if queries.args().keep_ub_checks {
        reject_custom_mir(tcx, items);
    }
''', ''),
    ('only local custom MIR is rejected', 'kani-compiler/src/kani_middle/mod.rs',
     '''            rustc_middle::ty::InstanceKind::Item(def_id) if tcx.is_mir_available(def_id) => {''',
     '''            rustc_middle::ty::InstanceKind::Item(def_id)
                if def_id.is_local() && tcx.is_mir_available(def_id) =>
            {'''),
    ('inlined custom MIR is accepted', 'kani-compiler/src/kani_middle/mod.rs',
     '''        for scope in body.source_scopes.iter() {''',
     '''        for scope in body.source_scopes.iter().take(0) {'''),
    ('the shims are not checked for inlined custom MIR', 'kani-compiler/src/kani_middle/mod.rs',
     '''            rustc_middle::ty::InstanceKind::Shim(_) => tcx.instance_mir(def),
''', ''),
    ('custom MIR is told by the crate\'s features', 'kani-compiler/src/kani_middle/mod.rs',
     '''        if body.is_custom_mir() {''', '''        if tcx.features().custom_mir() {'''),
    ('MIR inlining is accepted', 'kani-compiler/src/kani_compiler.rs',
     '''        if opts.unstable_opts.inline_mir == Some(true) {''', '''        if false {'''),
    ('rustc\'s UB checks are not checked', 'kani-compiler/src/kani_compiler.rs',
     '''    if args.keep_ub_checks && !opts.unstable_opts.ub_checks.unwrap_or(opts.debug_assertions) {''',
     '''    if false && args.keep_ub_checks {'''),
    ('rustc\'s UB checks are read from the debug assertions only', 'kani-compiler/src/kani_compiler.rs',
     '''    if args.keep_ub_checks && !opts.unstable_opts.ub_checks.unwrap_or(opts.debug_assertions) {''',
     '''    if args.keep_ub_checks && !opts.debug_assertions {'''),
    ('the driver asks only the local crate to check its rustc settings', 'kani-driver/src/call_single_file.rs',
     '''        flags.extend(self.kani_compiler_setting_checks());
        flags
    }''', '''        flags
    }'''),
    ('the driver asks no crate to keep rustc\'s UB checks', 'kani-driver/src/call_single_file.rs',
     '''            flags.push("--keep-ub-checks".into());''', ''),
    ('the driver keeps rustc\'s UB checks outside the ungated mode only', 'kani-driver/src/call_single_file.rs',
     '''        if features.contains(UnstableFeature::AliasingFootprintsUngated)
            && !self.args.prove_safety_only
        {''', '''        if !features.contains(UnstableFeature::AliasingFootprintsUngated) {'''),
    ('the std build does not check its rustc settings', 'kani-driver/src/call_cargo.rs',
     '''        kani_args.push(KaniArg::from("--ignore-global-asm"));
        kani_args.extend(self.kani_compiler_setting_checks());''',
     '''        kani_args.push(KaniArg::from("--ignore-global-asm"));'''),
    ('the CBMC allowlist accepts a flag with a value', RN,
     '''        } else if !(FLAGS.contains(&name) && inline.is_none()) {''',
     '''        } else if !FLAGS.contains(&name) {'''),
    ('the CBMC allowlist accepts --no-unwinding-assertions', RN,
     '''        "unwinding-assertions",
''', '''        "unwinding-assertions",
        "no-unwinding-assertions",
'''),
    # The stub's value havocs and the checks of values.
    ('bool and char count as complete under valid-value checks', CA,
     '''        Some(RigidTy::Bool | RigidTy::Char) => !any_bytes,''',
     '''        Some(RigidTy::Bool | RigidTy::Char) => true,'''),
    ('Option and Result count as complete under valid-value checks', CA,
     '''            !any_bytes
                && (tcx.is_diagnostic_item(rustc_span::sym::Option, internal)''',
     '''            (tcx.is_diagnostic_item(rustc_span::sym::Option, internal)'''),
    ('the stub\'s havocs count as complete under initialization checks', CA,
     '''            ) => !checks.uninit && ty.is_some_and(|ty| havoc_complete(tcx, ty, true, 0)),''',
     '''            ) => ty.is_some_and(|ty| havoc_complete(tcx, ty, true, 0)),'''),
    ('a modifies target counts as complete for every value of its type', CA,
     '''            ) => !checks.uninit && ty.is_some_and(|ty| havoc_complete(tcx, ty, true, 0)),''',
     '''            ) => !checks.uninit && ty.is_some_and(|ty| havoc_complete(tcx, ty, checks.valid, 0)),'''),
    ('the stub\'s raw pointer havocs count as complete under initialization checks', CA,
     '''            ) => !checks.uninit,
            // The result.''',
     '''            ) => true,
            // The result.'''),
    ('the stub\'s havocs ignore the valid-value checks', CA,
     '''havoc_complete(tcx, ty, checks.valid, 0)''',
     '''havoc_complete(tcx, ty, false, 0)'''),
    ('the valid-value checks are not read', CA,
     '''        valid: checks.contains(&ExtraChecks::Validity),''',
     '''        valid: false,'''),
    # The proof's statics.
    ('the statics are havocked only at the harness\'s start', FP,
     '''            if f.ungated {
                super::mem::havoc_statics();
            }
            // Every bit stored in memory before this call is forgotten''',
     '''            // Every bit stored in memory before this call is forgotten'''),
    ('the statics are havocked after the snapshot', FP,
     '''            if f.ungated {
                super::mem::havoc_statics();
            }
            // Every bit stored in memory before this call is forgotten: it was computed for the
            // harness's own choice of slots (`aliasing_forget_all`).
            aliasing_forget_all();
            let s = wfp_m!();
            // The harness's state, for the return (`watched_fp_leave`).
            f.pre = watched_m::watched_copy(s);''',
     '''            // Every bit stored in memory before this call is forgotten: it was computed for the
            // harness's own choice of slots (`aliasing_forget_all`).
            aliasing_forget_all();
            let s = wfp_m!();
            // The harness's state, for the return (`watched_fp_leave`).
            f.pre = watched_m::watched_copy(s);
            if f.ungated {
                super::mem::havoc_statics();
            }'''),
    ('the statics are havocked at the harness\'s start, not at the call', FP,
     '''            if f.ungated {
                super::mem::havoc_statics();
            }
            // Every bit stored in memory before this call is forgotten''',
     '''            if f.depth == 0 && false {
                super::mem::havoc_statics();
            }
            // Every bit stored in memory before this call is forgotten'''),
    ('the havoc of the statics skips thread-locals', HK,
     '''                    && !sym.is_static_const
                    && !name.starts_with("__CPROVER")''',
     '''                    && !sym.is_static_const
                    && !sym.is_thread_local
                    && !name.starts_with("__CPROVER")'''),
    ('interior-mutable statics are constants', OP,
     '''            (is_definitely_const || alloc.mutability == Mutability::Not) && !has_interior_mutabity,''',
     '''            is_definitely_const || alloc.mutability == Mutability::Not,'''),
    ('the havoc of the statics skips extern statics', HK,
     '''                    && !sym.is_static_const
                    && !name.starts_with("__CPROVER")''',
     '''                    && !sym.is_static_const
                    && !sym.is_extern
                    && !name.starts_with("__CPROVER")'''),
    ('the checks\' state is left out by name', HK,
     '''                    && !excluded.contains(*name)''',
     '''                    && !name.contains("kani")'''),
    ('the checks\' state widened past its markers', HK,
     '''    "KaniUntypedWriteState",
];''',
     '''    "KaniUntypedWriteState",
    "KaniUserState",
];'''),
    ('a static the havoc cannot write is skipped', HK,
     '''                if self.havoc_writable(&typ) {''',
     '''                if !self.havoc_writable(&typ) {
                    Stmt::skip(loc)
                } else if true {'''),
    ('an incomplete static counts as writable', HK,
     '''            | Type::FlexibleArray { .. } => false,
            tagged @''',
     '''            | Type::FlexibleArray { .. } => true,
            tagged @'''),
    ('the record counts a proof without the havoc of the statics', RN,
     '''                            && !record.should_panic
                            && record.static_havoc
                            && record.below_one.contains(&instance)
                            && record.generated.contains_key(&instance)''',
     '''                            && !record.should_panic
                            && record.below_one.contains(&instance)
                            && record.generated.contains_key(&instance)'''),
    ('the havoc of the statics reaches no cover', HK,
     '''        stmts.push(self.codegen_assert(
            Expr::bool_false(),
            PropertyClass::AliasingFootprintCover,
            kani_metadata::FOOTPRINT_PROOF_STATIC_HAVOC_COVER,
            loc,
        ));''', ''),
    ('the havoc of the statics checked against the contract\'s write set', HK,
     '''pub const HAVOC_STATICS_FN: &str = "__VERIFIER_kani_havoc_statics";''',
     '''pub const HAVOC_STATICS_FN: &str = "__kani_havoc_statics";'''),
    ('--dfcc only with loop contracts', GI,
     '''        if !is_loop_contracts_enabled && harness.contract.is_none() {''',
     '''        if !is_loop_contracts_enabled {'''),
    ('every marked static is left out of the harness\'s havoc', CON,
     '''                matches!(
                    marker.as_str(),
                    "KaniAliasingState"
                        | "KaniAliasingCallState"
                        | "KaniAliasingWatchedState"
                        | "KaniAliasingAlarmLabel"
                )''',
     '''                !marker.is_empty()'''),
    # The keeps' bound and the exclusions that stay.
    ('the keeps\' bound counts three', FP,
     '''            wfp!().pk_below_w >= 2''', '''            wfp!().pk_below_w >= 3'''),
    ('the count of keeps below a body\'s node never grows', FP,
     '''                if below_w {
                    f.pk_below_w = core::intrinsics::saturating_add(f.pk_below_w, 1);
                }''', ''),
    ('the keeps\' bound only below an interior-mutable Reserved node', FP,
     '''            wfp!().pk_below_w >= 2''',
     '''            (wfp!().pk_below_w >= 2) & watched_m::watched_fp_w_reserved_im(wfp_m!())'''),
    ('the record ignores the keeps\' bound', RN,
     '''                            && record.below_one.contains(&instance)
                            && record.generated.contains_key(&instance)''',
     '''                            && record.generated.contains_key(&instance)'''),
    ('an undecided cover counts as never satisfied', RN,
     '''            matches!(property.status, CheckStatus::Unsatisfiable | CheckStatus::Unreachable);''',
     '''            matches!(
                property.status,
                CheckStatus::Unsatisfiable | CheckStatus::Unreachable | CheckStatus::Undetermined
            );'''),
    ('a loop head after a stub passes in the ungated mode', FP,
     '''            if f.ungated & f.stubbed {
                super::unsupported(MSG_FP_LOOP_UNGATED);
            }''', ''),
    ('a footprint whose function recurses passes the gate', CA,
     '''                            && !stub.clause_assumes
                            && !stub.owner_recursive;''',
     '''                            && !stub.clause_assumes;'''),
    # The whole arm lists of the stub's value havocs.
    ('slice targets fall to the default arm', CA,
     '''                KaniFunction::Model(KaniModel::WriteAnySlim | KaniModel::WriteAnySlice)
                | KaniFunction::Intrinsic(KaniIntrinsic::WriteAny),
            ) => !checks.uninit && ty.is_some_and(|ty| havoc_complete(tcx, ty, true, 0)),''',
     '''                KaniFunction::Model(KaniModel::WriteAnySlim)
                | KaniFunction::Intrinsic(KaniIntrinsic::WriteAny),
            ) => !checks.uninit && ty.is_some_and(|ty| havoc_complete(tcx, ty, true, 0)),'''),
    ('slim targets fall to the default arm', CA,
     '''                KaniFunction::Model(KaniModel::WriteAnySlim | KaniModel::WriteAnySlice)
                | KaniFunction::Intrinsic(KaniIntrinsic::WriteAny),
            ) => !checks.uninit && ty.is_some_and(|ty| havoc_complete(tcx, ty, true, 0)),''',
     '''                KaniFunction::Model(KaniModel::WriteAnySlice)
                | KaniFunction::Intrinsic(KaniIntrinsic::WriteAny),
            ) => !checks.uninit && ty.is_some_and(|ty| havoc_complete(tcx, ty, true, 0)),'''),
    ('the result havoc falls to the default arm', CA,
     '''                KaniFunction::Model(KaniModel::Any)
                | KaniFunction::Intrinsic(KaniIntrinsic::AnyModifies),''',
     '''                KaniFunction::Intrinsic(KaniIntrinsic::AnyModifies),'''),
    ('a fast path: without checks of values every havoc is complete', CA,
     '''fn stub_havoc_complete(tcx: TyCtxt, body: &Body, checks: ValueChecks) -> bool {
''',
     '''fn stub_havoc_complete(tcx: TyCtxt, body: &Body, checks: ValueChecks) -> bool {
    if !checks.valid && !checks.uninit {
        return true;
    }
'''),
    ('an extra complete type before the ADT arm', CA,
     '''        Some(RigidTy::Adt(def, args)) => {
            let internal = rustc_internal::internal(tcx, def.def_id());
            !any_bytes''',
     '''        Some(RigidTy::Adt(def, _)) if def.trivial_name().starts_with("NonZero") => !any_bytes,
        Some(RigidTy::Adt(def, args)) => {
            let internal = rustc_internal::internal(tcx, def.def_id());
            !any_bytes'''),
    ('references counted complete', CA,
     '''                    arg.ty().is_none_or(|ty| havoc_complete(tcx, *ty, any_bytes, depth + 1))
                })
        }
        _ => false,''',
     '''                    arg.ty().is_none_or(|ty| havoc_complete(tcx, *ty, any_bytes, depth + 1))
                })
        }
        Some(RigidTy::Ref(..)) => true,
        _ => false,'''),
    ('the contract pass maps a havoc to a model the rule does not list', 'kani-compiler/src/kani_middle/transform/contracts.rs',
     '''        let kani_write_any_str = kani_fns.get(&KaniModel::WriteAnyStr.into()).copied();''',
     '''        let kani_write_any_str = kani_fns.get(&KaniModel::WriteAnyStr.into()).copied();
        let _kani_any_box = kani_fns.get(&KaniModel::AnyBox.into()).copied();'''),
    # The inputs' values.
    ('a reference\'s pointee counts as covered byte by byte', CA,
     '''            _ if ptr_ty.kind().is_raw_ptr() && size <= window => None,''',
     '''            _ if size <= window || ptr_ty.kind().is_ref() => None,'''),
    ('an unsized input needs no check', CA,
     '''            return if free { None } else { Some(unknown) };''',
     '''            return None;'''),
    ('an input whose values the checks cannot tell needs no check', CA,
     '''            ValueCheck::Unknown => Some(unknown),''',
     '''            ValueCheck::Unknown => None,'''),
    ('a stored pointer\'s pointee is not checked', CA,
     '''                                if let Some(valid) = self.fp_input_valid(body, &ptr, 0) {
                                    self.insert(body, valid, &mut source, InsertPosition::Before);
                                }''', ''),
    ('an invalid input leaves the placement known', FP,
     '''            if !valid {
                wfp!().a_unknown = true;
            }''', ''),
    ('the input check runs outside specification mode', FP,
     '''            aliasing_spec(true);
            // SAFETY: the bytes are allocated (above).''',
     '''            // SAFETY: the bytes are allocated (above).'''),
    ('a stub passes its gate with initialization checks', CA,
     '''                            && !self.pass.value_checks.uninit
                            && phase == 5''',
     '''                            && phase == 5'''),
    # Which types the checks of values can tell, and the checks of arguments and results.
    ('a direct-tag enum with a gap in its discriminants counts as exact', CA,
     '''                && values.len() as u128 == span + 1''', ''),
    ('an enum whose tag is no scalar of its layout counts as exact', CA,
     '''        _ => None,
    };
    let at_zero''',
     '''        _ => Some(tag),
    };
    let at_zero'''),
    ('a tag that is not at offset 0 counts as the one the predicate checks', CA,
     '''        Some(Scalar::Initialized { value, valid_range }) if at_zero && first == Some(tag) => {''',
     '''        Some(Scalar::Initialized { value, valid_range }) if first == Some(tag) => {'''),
    ('a first scalar that is not the tag counts as the tag', CA,
     '''        Some(Scalar::Initialized { value, valid_range }) if at_zero && first == Some(tag) => {''',
     '''        Some(Scalar::Initialized { value, valid_range }) if at_zero => {'''),
    ('a discriminant outside the tag\'s valid range counts as checked', CA,
     '''                && values.iter().all(|value| value.wrapping_sub(range.start) & mask <= span)
''', ''),
    ('niche values and the untagged variant\'s range that do not fill the scalar\'s range count as exact', CA,
     '''                && fills
''', ''),
    ('niche values that overlap the untagged variant\'s range count as filling it', CA,
     '''                && (p_hi < n_lo || n_hi < p_lo)
''', ''),
    ('a slice reference counts as exact without its length check', CA,
     '''            || (lengths && matches!(pointee.kind(), K::Slice(_) | K::Str))''',
     '''            || matches!(pointee.kind(), K::Slice(_) | K::Str)'''),
    ('a type without a predicate counts as checked', CA,
     '''        Err(_) => ValueCheck::Unknown,''',
     '''        Err(_) => ValueCheck::Exact,'''),
    ('the predicate drops the requirement of a scalar', CV,
     '''        FieldsShape::Primitive => Ok(ty_req()),''',
     '''        FieldsShape::Primitive => Ok(vec![]),'''),
    # The exact set, arm by arm: each edit widens the types the checks rely on the predicate for.
    ('a type past the depth bound counts as exact', CA,
     '''    use rustc_middle::ty::TyKind as K;
    if depth > 16 {
        return false;
    }''',
     '''    use rustc_middle::ty::TyKind as K;
    if depth > 16 {
        return true;
    }'''),
    ('a reference to a trait object counts as exact', CA,
     '''            || (lengths && matches!(pointee.kind(), K::Slice(_) | K::Str))''',
     '''            || (lengths && matches!(pointee.kind(), K::Slice(_) | K::Str))
            || matches!(pointee.kind(), K::Dynamic(..))'''),
    ('a pattern type over char counts as exact', CA,
     '''            K::RawPtr(pointee, _) => thin(pointee),
            _ => false,
        },''',
     '''            K::RawPtr(pointee, _) => thin(pointee),
            _ => true,
        },'''),
    ('an array counts as exact whatever its element', CA,
     '''        K::Array(elem, _) => {
            validity_exact(tcx, stable(Unnormalized::new(elem)), depth + 1, lengths)
        }''',
     '''        K::Array(_, _) => true,'''),
    ('a tuple counts as exact when one of its fields is', CA,
     '''        K::Tuple(fields) => fields
            .iter()
            .all(|field| validity_exact(tcx, stable(Unnormalized::new(field)), depth + 1, lengths)),''',
     '''        K::Tuple(fields) => fields
            .iter()
            .any(|field| validity_exact(tcx, stable(Unnormalized::new(field)), depth + 1, lengths)),'''),
    ('a closure counts as exact whatever it captures', CA,
     '''        K::Closure(_, args) => {
            args.as_closure().upvar_tys().iter().all(|field| {
                validity_exact(tcx, stable(Unnormalized::new(field)), depth + 1, lengths)
            })
        }''',
     '''        K::Closure(..) => true,'''),
    ('a transparent wrapper (a struct of one field) counts as exact whatever its field', CA,
     '''            (!def.is_box() || inhabited(args.type_at(0)))
                && def.all_fields().all(|field| {''',
     '''            (!def.is_box() || inhabited(args.type_at(0)))
                && def.all_fields().count() == 1 || def.all_fields().all(|field| {'''),
    ('an enum counts as exact whatever its layout', CA,
     '''        K::Adt(def, args) if def.is_enum() => {
            enum_validity_exact(tcx, ty, def, args, depth, lengths)
        }''',
     '''        K::Adt(def, args) if def.is_enum() => true,'''),
    ('the never type counts as exact', CA,
     '''        K::Adt(..)
        | K::Never
        | K::FnDef(..)''',
     '''        K::Never => true,
        K::Adt(..)
        | K::FnDef(..)'''),
    ('a trait object counts as exact', CA,
     '''        | K::Slice(_)
        | K::Dynamic(..)
        | K::Foreign(_)''',
     '''        | K::Slice(_)
        | K::Foreign(_)'''),
    ('an enum without variants counts as exact', CA,
     '''        VariantsShape::Empty => false,''',
     '''        VariantsShape::Empty => true,'''),
    ('a one-variant enum with a stored tag counts as exact', CA,
     '''            def.repr().int.is_none()
                && !def.repr().c()
                && def.variants()''',
     '''            def.variants()'''),
    ('a niche enum whose untagged variant is among its niche variants counts as exact', CA,
     '''                && !niche.contains(&untagged)
''',
     ''''''),
    ('a niche enum whose other variants have fields counts as exact', CA,
     '''                    } else {
                        variant.fields.is_empty()
                    }''',
     '''                    } else {
                        variant.fields.iter().all(field_exact)
                    }'''),
    ('a niche enum whose layout is no single scalar counts as exact', CA,
     '''            matches!(shape.value_repr, ValueRepr::Scalar(_))
                && fills''',
     '''            true
                && fills'''),
    ('a directly tagged enum with a field that is not exact counts as exact', CA,
     '''                && def.variants().iter().all(|variant| variant.fields.iter().all(field_exact))''',
     ''''''),
    ('an unsized type counts as checked', CA,
     '''    if !ty.layout().is_ok_and(|layout| layout.shape().is_sized())
        || !validity_exact(tcx, ty, 0, lengths)''',
     '''    if !validity_exact(tcx, ty, 0, lengths)'''),
    ('a by-value argument is not checked', CA,
     '''                if let Some(check) = self.fp_value_valid(local, ty) {''',
     '''                if let Some(check) = None::<Action> {'''),
    ('a by-value argument the checks can tell is not checked', CA,
     '''            ValueCheck::Exact => Some(Action::FpArgValueValid { local }),''',
     '''            ValueCheck::Exact => None,'''),
    ('a slice reference longer than isize::MAX bytes passes', FP,
     '''            if overflow | (bytes > isize::MAX as usize) {''',
     '''            if overflow {'''),
    ('the proof does not check its result', CA,
     '''                    before.push(Action::FpResultValid);''', ''),
    ('a result whose values the checks cannot tell passes the stub', CA,
     '''                            && value_check(tcx, ty, false) != ValueCheck::Unknown''', ''),
    ('an unreadable input passes as a value', FP,
     '''            if !unsafe { super::mem::is_allocated(ptr as *const (), core::mem::size_of::<T>()) } {
                wfp!().a_unknown = true;
                return;
            }''',
     '''            if !unsafe { super::mem::is_allocated(ptr as *const (), core::mem::size_of::<T>()) } {
                return;
            }'''),
    ('loop contracts pass where a panic ends an execution without a failure', CA,
     '''            self.pass.panic_not_failure.filter(|_| loop_contract_present(self.tcx, body));''',
     '''            self.pass.panic_not_failure.filter(|_| false);'''),
    ('only the first harness of a unit is read for should_panic', CA,
     '''    unit.harnesses.iter().find_map(|harness| harness_panic_not_failure(tcx, queries, *harness))''',
     '''    unit.harnesses.iter().take(1).find_map(|harness| harness_panic_not_failure(tcx, queries, *harness))'''),
    ('a harness that expects a panic is no way a panic ends an execution', CA,
     '''        Some(PanicNotFailure::ShouldPanic)
    } else if checks_contract_permitting_panics(tcx, queries, harness) {''',
     '''        None
    } else if checks_contract_permitting_panics(tcx, queries, harness) {'''),
    ('a contract check that permits panics is no way a panic ends an execution', CA,
     '''    } else if checks_contract_permitting_panics(tcx, queries, harness) {''',
     '''    } else if false {'''),
    ('--prove-safety-only is no way a panic ends an execution', CA,
     '''    if queries.args().prove_safety_only {
        return Some(PanicNotFailure::SafetyOnly);
    }''',
     '''    if queries.args().prove_safety_only && false {
        return Some(PanicNotFailure::SafetyOnly);
    }'''),
    ('a footprint stub passes its gate where a panic ends an execution without a failure', CA,
     '''                if !self.pass.footprints_ungated || self.pass.panic_not_failure.is_some() {''',
     '''                if !self.pass.footprints_ungated {'''),
    ('the ungated gate ignores the ways a panic ends an execution', CA,
     '''                            && self.pass.panic_not_failure.is_none()
''', ''),
    ('the panic shortcut ignores the ways a panic ends an execution', CA,
     '''        && panic_not_failure.is_none()
        && unit.stubs.is_empty()''',
     '''        && unit.stubs.is_empty()'''),
    ('the panic shortcut reads no way a panic ends an execution', MO,
     '''                    unit,
                    panic_not_failure,
                ),''',
     '''                    unit,
                    None,
                ),'''),
    ('a fourth way: codegen also assumes panics under another flag', AS,
     '''        } else if property_class == PropertyClass::Panic && self.queries.args().prove_safety_only {''',
     '''        } else if property_class == PropertyClass::Panic
            && (self.queries.args().prove_safety_only || self.queries.args().no_assert_contracts)
        {'''),
    ('a fourth way: the driver counts any failure as the expected panic', CC,
     '''    let status = if should_panic {''',
     '''    let status = if should_panic || false {'''),
    # Mutants that weaken the input, range, escape and clause checks in ways the earlier mutants miss.
    ('the input check runs only for pointers into the tracked object', FP,
     '''        fn watched_fp_arg_valid<T>(ptr: *const T) {
            if wfp_calls!(spec) != 0 {
                return;
            }''',
     '''        fn watched_fp_arg_valid<T>(ptr: *const T) {
            if wfp_calls!(spec) != 0 {
                return;
            }
            if super::mem::pointer_object(ptr as *const u8) != wfp_m!().tracked_object_id {
                return;
            }'''),
    ('the range check skips the sources of a stub with a window', CA,
     '''            _ => pointee,
        };
        match value_check(self.tcx, elem_ty, false) {''',
     '''            _ => pointee,
        };
        if self.fp.stub_args.is_some() {
            return None;
        }
        match value_check(self.tcx, elem_ty, false) {'''),
    ('the result havoc falls to the default arm', CA,
     '''                KaniFunction::Model(KaniModel::Any)
                | KaniFunction::Intrinsic(KaniIntrinsic::AnyModifies),
            ) => {''',
     '''                KaniFunction::Intrinsic(KaniIntrinsic::AnyModifies),
            ) => {'''),
    ('the call site exempts atomic additions before the read-modify-write arm', CA,
     '''                        name if is_atomic_rmw(name) => self.escape_rmw(body, &args[0], &mut after),''',
     '''                        "atomic_xadd" | "atomic_xsub" => {}
                        name if is_atomic_rmw(name) => self.escape_rmw(body, &args[0], &mut after),'''),
    # Integer words and read-modify-writes of atomics.
    ('a stored integer word is not read as a pointer', CA,
     '''        let (words, complete) = self.int_word_paths(ty);''',
     '''        let (words, complete) = (Vec::<Vec<PathElem>>::new(), true);'''),
    ('an incomplete walk of integer words is complete', CA,
     '''        if !complete {
            out.push(Action::FpEscapeUnknown { frame });
        }''', ''),
    ('only 16-byte integers are words', CA,
     '''            layout.shape().size.bytes() >= MachineInfo::target().pointer_width.bytes()''',
     '''            layout.shape().size.bytes() > MachineInfo::target().pointer_width.bytes()'''),
    ('a long array of integer words counts as complete', CA,
     '''                    return !self.may_hold_int_word(elem);''',
     '''                    return true;'''),
    ('a fetch_or is no read-modify-write', CA,
     '''        && !["atomic_load", "atomic_store", "atomic_xchg", "atomic_cxchg"]''',
     '''        && !["atomic_load", "atomic_store", "atomic_xchg", "atomic_cxchg", "atomic_or"]'''),
    ('a read-modify-write of a pointer is an integer\'s', CA,
     '''            (Some(pointee), Some(place)) if !is_prov_leaf(pointee) => {''',
     '''            (Some(pointee), Some(place)) => {'''),
    ('a read-modify-write of an atomic leaves the escape bit alone', CA,
     '''                        name if is_atomic_rmw(name) => self.escape_rmw(body, &args[0], &mut after),
''', ''),
    # The bindings and writes of the panic ways, the classes of the codegen, and the walks' helpers (rule 27).
    ("the transform shadows the unit's list of panic ways and drops --prove-safety-only", MO,
     '''        let panic_not_failure = check_aliasing::panic_not_failure(tcx, queries, unit);
''',
     '''        let panic_not_failure = check_aliasing::panic_not_failure(tcx, queries, unit);
        let panic_not_failure = panic_not_failure
            .filter(|way| *way != check_aliasing::PanicNotFailure::SafetyOnly);
'''),
    ('the pass rewrites its list of panic ways before the walk of the clauses reads it', CA,
     '''        let panic_cut = matches!(
            self.panic_not_failure,''',
     '''        self.panic_not_failure =
            self.panic_not_failure.filter(|way| *way == PanicNotFailure::ShouldPanic);
        let panic_cut = matches!(
            self.panic_not_failure,'''),
    ('a shadowing binding drops --prove-safety-only from the loop-contract rule', CA,
     '''        let loop_panic_cut =
            self.pass.panic_not_failure.filter(|_| loop_contract_present(self.tcx, body));
''',
     '''        let loop_panic_cut =
            self.pass.panic_not_failure.filter(|_| loop_contract_present(self.tcx, body));
        let loop_panic_cut = loop_panic_cut.filter(|way| *way != PanicNotFailure::SafetyOnly);
'''),
    ('the codegen units merge harnesses whose panic ways differ', CU,
     '''        let key = (contracts, stub_map, panics);''',
     '''        let key = (contracts, stub_map, panics.is_some());'''),
    ('the check of an uninhabited type gets the class of a panic through a glob import', IN,
     '''            return self.codegen_fatal_error(
                PropertyClass::SafetyCheck,
                &format!("attempted to instantiate uninhabited type `{}`", *target_ty),''',
     '''            return self.codegen_fatal_error(
                {
                    use PropertyClass::*;
                    Panic
                },
                &format!("attempted to instantiate uninhabited type `{}`", *target_ty),'''),
    ('every unsupported construct gets the class of a panic through a glob import', AS,
     '''        entry.push(loc);

        self.codegen_assert_assume(
            Expr::bool_false(),
            PropertyClass::UnsupportedConstruct,''',
     '''        entry.push(loc);

        self.codegen_assert_assume(
            Expr::bool_false(),
            {
                use PropertyClass::*;
                Panic
            },'''),
    ('an unreachable terminator gets the class of a panic through a glob import', ST,
     '''            TerminatorKind::Unreachable => self.codegen_assert_assume_false(
                PropertyClass::Unreachable,''',
     '''            TerminatorKind::Unreachable => self.codegen_assert_assume_false(
                {
                    use PropertyClass::*;
                    Panic
                },'''),
    ('rvalue_is_local takes a projected operand of a frame local for a frame local', CA,
     '''    let operand_is_local = |operand: &Operand| match operand {
        Operand::Copy(place) | Operand::Move(place) => {
            place.projection.is_empty() && local.contains(&place.local)
        }''',
     '''    let operand_is_local = |operand: &Operand| match operand {
        Operand::Copy(place) | Operand::Move(place) => local.contains(&place.local),'''),
    ('ClauseFrame takes a projected operand of a frame local for a frame local', CA,
     '''            Operand::Copy(place) | Operand::Move(place) => {
                place.projection.is_empty() && self.local.contains(&place.local)
            }''',
     '''            Operand::Copy(place) | Operand::Move(place) => self.local.contains(&place.local),'''),
    ('the driver records a should_panic proof as an ordinary one', RN,
     '''                        should_panic: result.harness.attributes.should_panic,''',
     '''                        should_panic: false && result.harness.attributes.should_panic,'''),
    ('the setter of panics_if loses its marker', LIB,
     '''            #[kanitool::fn_marker = "SetPanicsIfModel"]''',
     '''            #[kanitool::fn_marker = "SetPanicsIfModelRenamed"]'''),
    ('the reach scan reads a fallback body as writing nothing', CA,
     '''        if !matches!(instance.kind, InstanceKind::Item | InstanceKind::Shim) && !fallback {
            return Reach::everything();
        }
''',
     '''        if !matches!(instance.kind, InstanceKind::Item | InstanceKind::Shim) && !fallback {
            return Reach::everything();
        }
        if fallback {
            return Reach { runs: true, ..Reach::default() };
        }
'''),
    ("a shadowing binding keeps the loop rule's effects only where a panic way applies", CA,
     '''        let loop_effects = loop_contract_effects(self.tcx, body);
''',
     '''        let loop_effects = loop_contract_effects(self.tcx, body);
        let loop_effects = loop_effects && self.pass.panic_not_failure.is_some();
'''),
    ('an unreachable terminator gets the class of a cover', ST,
     '''            TerminatorKind::Unreachable => self.codegen_assert_assume_false(
                PropertyClass::Unreachable,''',
     '''            TerminatorKind::Unreachable => self.codegen_assert_assume_false(
                PropertyClass::Cover,'''),
    ('an unreachable terminator gets the class of a cover through a type alias', ST,
     '''            TerminatorKind::Unreachable => self.codegen_assert_assume_false(
                PropertyClass::Unreachable,''',
     '''            TerminatorKind::Unreachable => self.codegen_assert_assume_false(
                {
                    type Class = PropertyClass;
                    Class::Cover
                },'''),
    ('an unreachable terminator gets its class from a string', ST,
     '''            TerminatorKind::Unreachable => self.codegen_assert_assume_false(
                PropertyClass::Unreachable,''',
     '''            TerminatorKind::Unreachable => self.codegen_assert_assume_false(
                "panic".parse().unwrap(),'''),
    ('an unreachable terminator gets the class of a cover through a renamed import', ST,
     ('''use super::{PropertyClass, bb_label};''',
      '''            TerminatorKind::Unreachable => self.codegen_assert_assume_false(
                PropertyClass::Unreachable,'''),
     ('''use super::{PropertyClass, PropertyClass as Class, bb_label};''',
      '''            TerminatorKind::Unreachable => self.codegen_assert_assume_false(
                Class::Cover,''')),
    # The proof's most general caller at a byte of read-only memory (rule 28).
    ('the proof\'s caller holds no slot at any byte, not only at read-only ones', FP,
     '''            super::assume(!read_only | (s.chosen == 0));''',
     '''            super::assume(s.chosen == 0);'''),
    ('the proof\'s caller holds no slot at the bytes that are not read-only', FP,
     '''            super::assume(!read_only | (s.chosen == 0));''',
     '''            super::assume(read_only | (s.chosen == 0));'''),
    ('the read-only guard of the proof\'s caller asks about the monitor\'s own object', FP,
     '''            let read_only = unsafe { *(&raw const TRACKED_READ_ONLY) };''',
     '''            let read_only = super::mem::is_read_only_object(super::mem::pointer_object(&raw const *s as *const u8));'''),
    ('the read-only assumption constrains the harness\'s state, before the havoc chooses the caller\'s', FP,
     ('''            let read_only = unsafe { *(&raw const TRACKED_READ_ONLY) };
            super::assume(!read_only | (s.chosen == 0));
''',
      '''            let ok = watched_m::watched_fp_havoc('''),
     ('''''',
      '''            let read_only = unsafe { *(&raw const TRACKED_READ_ONLY) };
            super::assume(!read_only | (s.chosen == 0));
            let ok = watched_m::watched_fp_havoc(''')),
    ('the read-only assumption moves to the end check, after the body\'s checks', FP,
     ('''            let read_only = unsafe { *(&raw const TRACKED_READ_ONLY) };
            super::assume(!read_only | (s.chosen == 0));
''',
      '''            let s = wfp_m!();
            let m = f.m1.chosen;'''),
     ('''''',
      '''            let s = wfp_m!();
            super::assume(!unsafe { *(&raw const TRACKED_READ_ONLY) } | (f.havoc_chosen == 0));
            let m = f.m1.chosen;''')),
    ('the read-only set takes every allocation of a global, writable ones too', OP,
     '''        if alloc.mutability == Mutability::Not {
            self.read_only_globals.insert(name.as_str().into());''',
     '''        if true {
            self.read_only_globals.insert(name.as_str().into());'''),
    ('thread-locals stay in the read-only set', SV,
     '''            self.read_only_globals.remove(&name);
''', ''),
    ('the read-only flag is set from the tracked offset, not the tracked object', WA,
     '''            unsafe { *(&raw mut TRACKED_READ_ONLY) = super::mem::is_read_only_object(obj) };''',
     '''            unsafe { *(&raw mut TRACKED_READ_ONLY) = super::mem::is_read_only_object(offset) };'''),
    # Every write and deallocation of read-only memory is reported (rule 29).
    ('the table monitor deallocates read-only memory without the read-only check', AL,
     '''                return read_only_write(monitor_dealloc(s, tag), true);''',
     '''                return monitor_dealloc(s, tag);'''),
    ('the table monitor deallocates read-only memory without the check where pointers were exposed', AL,
     '''            s.exposed = all;
            read_only_write(code, true)''',
     '''            s.exposed = all;
            code'''),
    ('the watched monitor deallocates read-only memory without the read-only check', WA,
     '''            let code = read_only_write(code, true);
            // Deallocating writes through the pointer.''',
     '''            // Deallocating writes through the pointer.'''),
    ('a deallocation does not assert that its memory is not read-only', CA,
     '''                self.insert_ub_check(
                    body,
                    code,
                    ACCESS_READ_ONLY,
                    MSG_READ_ONLY_DEALLOC,
                    source,
                    position,
                );
''', ''),
    ('a footprint stub\'s replay applies the rule of read-only memory, which a declared write the body never makes would break', FP,
     '''            watched_poison(code, is_write | free, free)''',
     '''            let code = read_only_write(code, is_write | free);
            watched_poison(code, is_write | free, free)'''),
    ('a footprint stub\'s replayed write asserts that it wrote no read-only memory', CA,
     '''                        if free {
                            self.insert_ub_check_labeled(
                                body,
                                code,
                                ACCESS_PROTECTED_DEALLOC,''',
     '''                        if is_write {
                            self.insert_ub_check_labeled(
                                body,
                                code,
                                ACCESS_READ_ONLY,
                                MSG_READ_ONLY,
                                label,
                                source,
                                position,
                            );
                        }
                        if free {
                            self.insert_ub_check_labeled(
                                body,
                                code,
                                ACCESS_PROTECTED_DEALLOC,'''),
    ('the table monitor\'s write of read-only memory passes', AL,
     '''                return read_only_write(code, is_write);''',
     '''                return code;'''),
    ('the table monitor\'s write of read-only memory passes where pointers were exposed', AL,
     '''            s.exposed = all;
            read_only_write(code, is_write)''',
     '''            s.exposed = all;
            code'''),
    ('the watched monitor\'s write of read-only memory passes', WA,
     '''            let code = read_only_write(code, is_write);
            // `UNMODELED_TAG`''',
     '''            // `UNMODELED_TAG`'''),
    ('a place write does not assert that it wrote no read-only memory', CA,
     '''                self.insert_read_only_check(body, code, is_write, source, position);
            }
            Action::AccessCount {''',
     '''            }
            Action::AccessCount {'''),
    ('a counted write does not assert that it wrote no read-only memory', CA,
     '''                self.insert_read_only_check(body, code, is_write, source, position);
            }
            Action::AtomicLoadWritable {''',
     '''            }
            Action::AtomicLoadWritable {'''),
    ('a write of bytes does not assert that it wrote no read-only memory', CA,
     '''                self.insert_read_only_check(body, code, is_write, source, position);
            }
            Action::CastPtr {''',
     '''            }
            Action::CastPtr {'''),
    ('is_read_only_object answers true for every object outside the read-only set', HK,
     '''        stmts.push(Stmt::ret(Some(Expr::c_false()), loc));
        self.symbol_table
            .update_fn_declaration_with_definition(READ_ONLY_OBJECT_FN, Stmt::block(stmts, loc));''',
     '''        stmts.push(Stmt::ret(Some(Expr::c_true()), loc));
        self.symbol_table
            .update_fn_declaration_with_definition(READ_ONLY_OBJECT_FN, Stmt::block(stmts, loc));'''),
    # The intrinsics' write flags and the proof's start's callees (rules 28 and 29).
    ('a compare-exchange counts as a read', CA,
     '''                let is_write = !name.starts_with("atomic_load");''',
     '''                let is_write = !name.starts_with("atomic_load") && !name.starts_with("atomic_cxchg");'''),
    ('write_bytes counts as a read', CA,
     '''            "write_bytes" | "volatile_set_memory" => {
                self.access_count(body, &args[0], Some(&args[2]), true, actions);''',
     '''            "write_bytes" | "volatile_set_memory" => {
                self.access_count(body, &args[0], Some(&args[2]), false, actions);'''),
    ('the proof\'s caller holds nothing at bytes 4 and up of every global, by an assumption in a callee of its start', FP,
     '''        fn fp_same_wt(a: &watched_m::WatchedState, b: &watched_m::WatchedState) -> bool {
''',
     '''        fn fp_same_wt(a: &watched_m::WatchedState, b: &watched_m::WatchedState) -> bool {
            super::assume(!(super::mem::is_global_object(a.tracked_object_id) & (a.tracked_offset >= 4)) | (a.chosen == 0));
'''),
    ('the proof\'s caller holds nothing at any global, by an assumption in a callee of its start', FP,
     '''        fn fp_same_wt(a: &watched_m::WatchedState, b: &watched_m::WatchedState) -> bool {
''',
     '''        fn fp_same_wt(a: &watched_m::WatchedState, b: &watched_m::WatchedState) -> bool {
            super::assume(!(super::mem::is_global_object(a.tracked_object_id)) | (a.chosen == 0));
'''),
]

# The mutants of the sites of the lifted items (static sources, `frees` items and keeps), in a
# file of their own.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from site_mutants_item_kinds import MUTANTS_ITEM_KINDS  # noqa: E402
MUTANTS += MUTANTS_ITEM_KINDS
# The mutants of the sites of loops with contracts and `kani::alias` predicates (in the
# ungated mode), in a file of their own.
from site_mutants_loops import MUTANTS_LOOPS  # noqa: E402
MUTANTS += MUTANTS_LOOPS


def cache_env(scratch):
    """The environment of the checks' runs: the directory where `check_item_kind_sites.py` keeps the
    facts of each file by a hash of its content, so that a mutant costs only the files it edits."""
    return {'KANI_SITE_CHECK_CACHE': os.path.join(scratch, '.site-check-cache')}


def check_fails(scratch, check):
    """Whether the site check `check` (script, argument) fails on `scratch`."""
    script, arg = check
    r = subprocess.run([sys.executable, '-I', os.path.join(scratch, VERUS, script),
                        os.path.join(scratch, arg)], capture_output=True, text=True,
                       env=dict(os.environ, **cache_env(scratch)))
    return r.returncode != 0


def run_checks(scratch):
    """The names of the site checks that fail on `scratch`."""
    return [check[0] for check in CHECKS if check_fails(scratch, check)]


def caught(scratch, order):
    """Whether a site check fails on `scratch`: the checks run in `order` until one fails, which then
    moves to the front of `order`, since the mutants of one site come together. One failing check
    catches a mutant, so the others need not run."""
    for i, check in enumerate(order):
        if check_fails(scratch, check):
            order.insert(0, order.pop(i))
            return True
    return False


def main(root):
    with tempfile.TemporaryDirectory() as scratch:
        for d in DIRS:
            keep = (lambda dir, names: [n for n in names if os.path.isfile(os.path.join(dir, n))
                                        and not (n.endswith('.expected') or n == 'expected')]) \
                if d in EXPECTED_ONLY else None
            shutil.copytree(os.path.join(root, d), os.path.join(scratch, d), ignore=keep)
        failed = run_checks(scratch)
        if failed:
            print(f'the site checks fail on the source: {", ".join(failed)}')
            return 1
        missed = []
        # `check_count_sites.py` pins most sites: it goes first (`caught`).
        order = sorted(CHECKS, key=lambda check: check[0] != 'check_count_sites.py')
        for mutant in MUTANTS:
            # One edit (name, file, old, new); several edits of one file, given as tuples applied in
            # order (name, file, (old, ...), (new, ...)); or several edits in order, of any files
            # (name, [(file, old, new), ...]).
            if len(mutant) == 2:
                name, edits = mutant
            else:
                name, rel, old, new = mutant
                pairs = zip(old, new) if isinstance(old, tuple) else [(old, new)]
                edits = [(rel, edit_old, edit_new) for edit_old, edit_new in pairs]
            saved = {}
            try:
                for rel, old, new in edits:
                    path = os.path.join(scratch, rel)
                    text = open(path).read()
                    saved.setdefault(path, text)
                    if text.count(old) != 1:
                        missed.append(f'{name}: its text is found {text.count(old)} times in {rel}')
                        break
                    open(path, 'w').write(text.replace(old, new))
                else:
                    if not caught(scratch, order):
                        missed.append(f'{name}: every site check passes')
            finally:
                for path, text in saved.items():
                    open(path, 'w').write(text)
        for m in missed:
            print(f'mutant not caught: {m}')
        if missed:
            return 1
        print(f'site_mutants: {len(MUTANTS)} mutants, each caught by a site check')
        return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else '.'))
