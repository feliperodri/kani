#!/usr/bin/env python3
"""Check, on the source, the sites that count a footprint stub's placement and the proof's
separate case (the script-based test `aliasing_count_sites` runs this).

usage: check_count_sites.py <kani repository root>

The stub theorem's covered placement and its separate case rest on code that no proof reads:
the lowering that counts the pointers of a stubbed call, the placement and extent checks, the
gate's expression, and the proof's separate case. A plausible edit of any of them (a precision edit, a
cost edit) can make the gate pass where the theorem does not hold. This script pins them:
  1. The placement check's lowering (`Action::FpArg`) visits every argument
     (`1..=body.arg_count()`), every pointer path of each (`flat_paths`), every pointer stored in
     their pointees (`stored_pointers`, an unknown pointer where it cannot find one), the words
     that may carry provenance (`prov_paths`, in the ungated mode), and counts an argument whose
     paths are incomplete (`flat_paths_complete`, and `prov_complete` without unions in the
     ungated mode) as an unknown pointer.
  2. `watched_fp_arg` counts every pointer into the tracked object: it returns early only in
     specification mode, for a pointer into another object or a null pointer, and, after marking
     the placement unknown, for a pointee of unknown size; `watched_fp_extent_arg` skips the same
     null pointers, before it records any pointer's object.
  3. `watched_fp_args_end` covers a placement only for a known one with at most one pointer, or
     generated within the window; `watched_fp_extent_end` asks its count to be the placement
     check's, and every other condition of its formula.
  4. The gate's expression (`watched_fp_gate_ok`) is the whole fragment (no exposure before the
     first stub, no pointer made from an integer, no havocked loop head, no head of a loop with a
     contract), the covered placement, the extent check, and the depth.
  5. The proof's separate check (`watched_fp_sep`) fails for two pointers into one object, a
     pointer into a global, a pointee of unknown size, and more pointers than it holds, and skips
     only a null pointer;
     `fp_sep_tight` asks an allocation that starts at the pointer and ends where its pointee or
     the footprint's last range in it ends, and never holds for an empty one.
  6. The compiler covers, at the proof's return, an execution with the harness's own pointers
     that the separate check fails for (`FOOTPRINT_PROOF_NOT_SEPARATE_COVER_PREFIX`), and the
     driver counts the separate case only where that cover is never satisfied.
  7. Every assignment into memory of a sized value reaches `store_tags` (and with it the escape
     bit), whatever its type; the escape bit's walk counts a union's bytes as unknown
     (`escape_paths_complete` is `prov_complete` without unions).
  8. `paths_complete` lists every kind of type, without a wildcard arm: only the kinds that hold
     no pointer (`bool`, `char`, integers, floats, `str`, `!`, function items, function
     pointers) are complete without a walk.
  9. The clause walk (`stub_clause_effects`) counts as an effect: a write outside the walk's
     frames (an assignment, a `copy_nonoverlapping` into memory that is not local), a call through
     a pointer, `kani::assume`, inline assembly, a call of a foreign function, of a function
     without a body, of one it cannot resolve, of one with an explicit tail call, of the register
     of a loop's contract (whose contract assumes that the loop exits), or of a Kani hook or
     intrinsic that `clause_hook_pure` or `clause_intrinsic_pure` does not list as free of
     effects; those two list every variant, without a wildcard, and count every hook that assumes
     or writes as an effect. It walks drop glue, with a frame pointer only for a dropped place of
     the frames; a Rust intrinsic outside `NON_WRITING_INTRINSICS` (a fixed list) with a pointer
     argument that is not local is an effect; `kani::any` and the replacement's own value havocs
     only of complete types, and its own assumption of its postconditions only, are not; past
     4096 functions, the answer is an effect. Its matches over statements and terminators list
     every kind, without a wildcard. The frames (`ClauseFrame`) leave out a call's destination and
     every local whose address is taken, and a place is local only with no dereference or one at
     its start.
 10. A harness's start runs once per execution: the compiler emits `aliasing_run_start` before
     the initialization at every harness's entry, and it fails as unsupported where the start
     already ran (`RUN_STARTED`, which only it sets).
 11. The head of every loop with a contract sets the flag that the gate's fragment reads
     (`watched_mark_past_loop_head`, at the end of `watched_aliasing_loop_head`), and the compiler
     emits the head (`Action::LoopHead`) for every such loop, with or without carried pointers.
 12. The proof's separate check (`Action::FpSep`) runs for every pointer path of every argument,
     the pointers stored in their pointees, and an unknown pointer where the paths are
     incomplete; an unknown pointer fails it (`watched_fp_sep_unknown`).
 13. `idata_points_into` counts an `extern` static, whose initial data Kani does not know, as
     pointing into every object.
 14. The driver's record keeps a harness gated where it relies on a footprint proof that did not
     verify in the run or is a `should_panic` harness, where its harness replaces functions with
     `#[kani::stub]` (the clause walk reads the bodies rustc built), and where the run weakens
     the checks: checks turned off, unwinding checks off, `--prove-safety-only`, an option that
     drops code or checks, a feature or CBMC argument outside the allowlists.
 15. A stub's value havocs count as complete (`stub_havoc_complete`) only where they can produce
     every output of the body that the run's checks tell apart: never with initialization checks
     (a body can leave uninitialized bytes); a `modifies` target's havoc, in every mode, only for
     the types whose every byte pattern is valid (`havoc_complete` with `any_bytes`: integers and
     floats, and arrays, slices and tuples of them; thin raw pointers), since a body can leave any
     byte pattern there through a cast pointer and a caller can read it back as bytes; the
     result's havoc also for `bool`, `char`, `Option` and `Result` without valid-value checks. The
     pass reads both checks from the run's options.
 16. A stubbed call's inputs hold values of their types where the proof covered them with values
     only: at the stub's entry, every argument pointer and every pointer stored in an argument's
     pointee whose pointee has invalid byte patterns, other than a raw pointer whose pointee fits
     in the generated harness's window, gets the check that its pointee holds a value of its type
     (`fp_input_valid`, `Action::FpArgValid`); an unsized one is an unknown pointer; the check, in
     specification mode, makes the placement unknown where the bytes are no value; and with
     initialization checks no stub passes its gate.
 17. A loop whose contract's clauses may have an effect fails closed: every function's
     instrumentation computes `loop_contract_effects` on its body and, where it holds, puts
     `Action::Unsupported` at the function's entry. It walks the closure of every register of a
     loop's contract (through references, resolved as `Fn`, an effect where it cannot) with the
     clause walk, without the calls of the predicates of `kani::alias` that it makes itself (the
     invariant's own clauses, `is_alias_predicate`), and the regions of every clause kind but a function contract's `modifies`, from
     the target of each start up to its ends, whose statements count; in them (`region_effects`),
     a write other than to a local, without a dereference, that only regions write (the locals
     written outside include the arguments, the return place, call destinations and inline
     assembly outputs; a statement outside that is a region's own, span included, is the loop
     transformation's copy of it), a copy into memory, inline assembly, and a call or drop whose place is not
     such a local or whose walk on its own (`clause_call_effects`, the clause walk) finds an effect,
     other than a panic, are effects; its match over statements lists every kind, and its match
     over terminators too.
 18. A footprint range's elements hold values of their type where the proof covered them with values
     only: in the ungated mode, the stub's placement item (phase 1) of a range of elements or bytes
     whose elements have invalid byte patterns, through any source but a raw pointer argument of
     the function's own whose pointee fits in the generated harness's window, gets the check
     (`fp_range_valid`, `Action::FpRangeValid`); the model reads, in specification mode, the
     element at an index left open among those the range touches, and an invalid one leaves the
     placement uncovered (the gate reads `covered`, which only the placement check sets).
Exit status 0 when every check holds."""
import os, re, sys

CA = os.path.join('kani-compiler', 'src', 'kani_middle', 'transform', 'check_aliasing.rs')
FP = os.path.join('library', 'kani_core', 'src', 'aliasing_footprint.rs')
RUNNER = os.path.join('kani-driver', 'src', 'harness_runner.rs')
CE = os.path.join('kani-compiler', 'src', 'kani_middle', 'clause_exits.rs')
CV = os.path.join('kani-compiler', 'src', 'kani_middle', 'transform', 'check_values.rs')
KI = os.path.join('kani-compiler', 'src', 'kani_middle', 'transform', 'kani_intrinsics.rs')

# The variants of `rustc_middle::ty::TyKind`.
TY_KINDS = ['Bool', 'Char', 'Int', 'Uint', 'Float', 'Adt', 'Foreign', 'Str', 'Array', 'Pat',
            'Slice', 'RawPtr', 'Ref', 'FnDef', 'FnPtr', 'UnsafeBinder', 'Dynamic', 'Closure',
            'CoroutineClosure', 'Coroutine', 'CoroutineWitness', 'Never', 'Tuple', 'View',
            'Alias', 'Param', 'Bound', 'Placeholder', 'Infer', 'Error']
POINTER_FREE = ['Bool', 'Char', 'Int', 'Uint', 'Float', 'Str', 'Never', 'FnDef', 'FnPtr']
# The variants of `rustc_public::mir::StatementKind` and `TerminatorKind`.
STATEMENT_KINDS = ['Assign', 'FakeRead', 'SetDiscriminant', 'StorageLive', 'StorageDead', 'StorageAlloc',
                   'PlaceMention', 'AscribeUserType', 'Coverage', 'Intrinsic', 'ConstEvalCounter',
                   'Nop']
TERMINATOR_KINDS = ['Goto', 'SwitchInt', 'Resume', 'Abort', 'Return', 'Unreachable', 'Drop', 'Call',
                    'Assert', 'InlineAsm']
# The Rust intrinsics that the clause walk takes as writing nothing through their pointers.
# The reviewed arm lists of the stub's value havocs (rule 15), as `code` gives them.
R_RANGE_VALID = (
    '{ if wfp_calls!(spec) != 0 { return; } let size = core::mem::size_of::<E>(); if (size == 0) '
    '| (hi <= lo) { return; } let (first, end) = if unit == FP_UNIT_BYTES { (lo / size, (hi - 1) '
    '/ size + 1) } else { (lo, hi) }; let index: usize = super::any_raw(); if (index < first) | '
    '(index >= end) { return; } let element = base.wrapping_add(index); if !unsafe { '
    'super::mem::is_allocated(element as *const (), size) } { wfp!().covered = false; return; } '
    'aliasing_spec(true); let valid = unsafe { super::mem::has_valid_value(element) }; '
    'aliasing_spec(false); if !valid { wfp!().covered = false; } }')
R_RANGE_UNKNOWN = (
    '{ if wfp_calls!(spec) != 0 { return; } wfp!().covered = false; }')
R_VALUE_VALID = (
    '{ if !self.pass.footprints_ungated || is_pointer(ty) || matches!(ty.kind().rigid(), '
    'Some(RigidTy::Adt(def, _)) if def.is_box()) { return None; } match value_check(self.tcx, '
    'ty, true) { ValueCheck::None => None, ValueCheck::Exact => Some(Action::FpArgValueValid { '
    'local }), ValueCheck::Unknown => Some(Action::FpArg { tag: TagValue::Const(UNKNOWN_TAG), '
    'ptr: None, generated: false, align: 1, }), } }')
R_LEN_VALID = (
    '{ if !self.pass.footprints_ungated { return None; } let ptr_ty = '
    'ptr.ty(body.locals()).ok()?; if !ptr_ty.kind().is_ref() && !self.is_box_pointer(ty, path) { '
    'return None; } let elem = match ptr_ty.kind().builtin_deref(true)?.ty.kind().rigid() { '
    'Some(RigidTy::Slice(elem)) => elem.layout().ok()?.shape().size.bytes() as u64, '
    'Some(RigidTy::Str) => 1, _ => return None, }; Some(Action::FpArgLenValid { ptr: '
    'ptr.clone(), elem }) }')
STUB_HAVOC_COMPLETE = (
    '{ body.blocks.iter().all(|block| { let TerminatorKind::Call { func, .. } = '
    '&block.terminator.kind else { return true }; let Ok(fn_ty) = func.ty(body.locals()) else { '
    'return true }; let TyKind::RigidTy(RigidTy::FnDef(def, args)) = fn_ty.kind() else { return '
    'true }; let ty = args.0.first().and_then(|arg| arg.ty()).copied(); match '
    'KaniFunction::try_from(def) { Ok( KaniFunction::Hook(KaniHook::AnyRaw) | '
    'KaniFunction::Model(KaniModel::WriteAnyRaw), ) => !checks.uninit, Ok( '
    'KaniFunction::Model(KaniModel::Any) | KaniFunction::Intrinsic(KaniIntrinsic::AnyModifies), '
    ') => { !checks.uninit && ty.is_some_and(|ty| { havoc_complete(tcx, ty, checks.valid, 0) && '
    'value_check(tcx, ty, false) != ValueCheck::Unknown }) } Ok( '
    'KaniFunction::Model(KaniModel::WriteAnySlim | KaniModel::WriteAnySlice) | '
    'KaniFunction::Intrinsic(KaniIntrinsic::WriteAny), ) => !checks.uninit && '
    'ty.is_some_and(|ty| havoc_complete(tcx, ty, true, 0)), '
    'Ok(KaniFunction::Model(KaniModel::WriteAnyStr)) => false, _ => true, } }) }')
HAVOC_COMPLETE = (
    '{ if depth > 16 { return false; } match ty.kind().rigid() { Some(RigidTy::Int(_) | RigidTy::Uint(_) '
    '| RigidTy::Float(_)) => true, Some(RigidTy::Bool | RigidTy::Char) => !any_bytes, '
    'Some(RigidTy::Tuple(fields)) => { fields.iter().all(|field| havoc_complete(tcx, *field, any_bytes, '
    'depth + 1)) } Some(RigidTy::Array(elem, _) | RigidTy::Slice(elem)) => { havoc_complete(tcx, *elem, '
    'any_bytes, depth + 1) } Some(RigidTy::Adt(def, args)) => { let internal = '
    'rustc_internal::internal(tcx, def.def_id()); !any_bytes && '
    '(tcx.is_diagnostic_item(rustc_span::sym::Option, internal) || '
    'tcx.is_diagnostic_item(rustc_span::sym::Result, internal)) && args.0.iter().all(|arg| { '
    'arg.ty().is_none_or(|ty| havoc_complete(tcx, *ty, any_bytes, depth + 1)) }) } _ => false, } }')
NON_WRITING = ['aggregate_raw_ptr', 'align_of_val', 'arith_offset', 'assume', 'atomic_load',
               'black_box', 'compare_bytes', 'discriminant_value', 'offset', 'ptr_guaranteed_cmp',
               'ptr_mask', 'ptr_metadata', 'ptr_offset_from', 'ptr_offset_from_unsigned', 'raw_eq',
               'read_via_copy', 'size_of_val', 'transmute', 'transmute_unchecked',
               'unaligned_volatile_load', 'volatile_load']


import hashlib

# The digests (sha256 of `code`) of the functions whose whole text a rule pins (rules 17 to 19).
DIGESTS = {
    # The places where a panic ends an execution without a failure (rule 23): Kani's codegen of a
    # panic (`--prove-safety-only`, the permitted panics of a contract check) and the driver's
    # verdict of a harness that expects a panic.
    'codegen_assert_assume': '751816095d94f3f22a71724fbf703f913203c11c1723d1264a6ed4fa010934b0',
    'panic_permitted_flag': '136d4917f50d5d1d19be91eb671ee86a79e870a299f6a2cc894851c79e518a1b',
    'verification_outcome_from_properties': '34464e0a7f6d1ef756cebf5bfd7340ac0a581ab335d7faf83d1edc32d9555923',
    'valid_value_body': '3fbc7c6cf2add3ec8e490a1f8a09364392fb5f3425fd367090937916be0e75b8',
    'build_limits': 'd5698a0376f9d3022d0b81d16343731b849701a835e1af5bb5363c32abb9d170',
    'validity_exact': 'ba95ec17f5ae78388277a189769ef7c6a2712ec3f8cec5c1a65f696aa4e341ac',
    'enum_validity_exact': 'b39f992c74e1a9a5beb58516d56b7a10125b2db21fc66980cbf39fa0366bf276',
    'ty_validity_per_offset': 'f3d12c8a2174b49a35ffe95cb7ecefa3de04ea981ee7ff7a63bf82717f892647',
    'try_from_ty': '2fdeda75c74332635c986a037e2dcb03b6656b6a6bedfd5a0d5a7e0d2386e7c6',
    'niche_payload_is_single_range': '1760ca17dd7b5e28b555d349321d32679a5d336d820b753cf9b604f75ec7207f',
    'loop_contract_effects': '43646c14a658dce5169329ceb44e7b230109ad3a4d76cd779bc4b6d09535a381',
    'region_effects': '521cce18bf9cb39bb2f98b470109bbf1fe6cfe85369dcd9f828ff8a786ead93e',
    'clause_call_effects': '0ade7128a1d02d3ff9c57d00bd50ed14aae96b2920fcc856426d92fb76bea90d',
    # The code a footprint proof runs before its simulation (rule 24).
    'footprint_clause_effects': '72d633d6d32ee5ad942c989bbfad8ea94941cb580d25fd8dd992af7baf8131be',
    'footprint_clause_regions': 'ecfb01509c7c030c0564147af2bd25b001a85b8361c021d0e927fa45b0cd67e5',
    'footprint_clause_may_panic': 'e6e41f6b56fadb67da3f9a61df09cdce362b6e7a28407fe43ec674c7d6b90a38',
    'clause_may_panic': '2c0e10a107652d6556f96a7b91dc2dbaa73b1f4ade5f25e63cb822a74f8063e5',
    'check_footprint_arm': '3b4f005007eb4448bb4d0604d01a9a0954fc6bb1d492f14bd172852153084853',
    'add_frees_targets': '1fe246151dd88aa26f0d6f6016ec4f4c900198ff8c8e40f7e7ee077700a377bf',
    'stub_clause_effects': '2fc14d4dac535159a1ba3c3714b9c96586105022bf675288e90cc0ff919edf39',
    'assert_message_classes': 'e0c5f6dce20330c23f20d3cd8043feebd2f84bfe67725a0b5a753d377240e357',
    'hook_assert': '2254161a9595fe651b23034e7d78a85e32200bd7c82f89980dd7c00736d6bc62',
    # The CBMC arguments that the ungated mode keeps (rule 30).
    'cbmc_arg_outside_allowlist': 'e1fbe0f3480949cf85d21b5f2e5915630d65d4bfe0c5372fc26bb36f1efc3101',
    # The check of reached custom MIR, written or inlined (rule 30).
    'reject_custom_mir': '46faa0751bd076e93edea6f4f66cc63058959b4b6049b94a47c48400e2ef0ad7',
    # The rustc settings on which every crate's compiler fails (rule 30).
    'check_rustc_settings': '04298031d449dd1160edb3128fc36d4dfe31e2cdb309b8fb084c917d69b02f11',
    'hook_panic_assert': 'ba4115387790e34aedcd649544176705c905cdb978807d1ca7bd5db8fd0bc3cb',
    'codegen_fatal_error': '7c928cb6b0a04eb0a9813e0128565b8dd1ed8d5e9a47446d196e7e7602bf81a3',
    'codegen_assert_assume_false': 'f246e3a1230acc307a34e170244e7a46f529e8d2264c4b2edd0eb6d2d349187c',
    'bracket_clause_expr': '9151b918b1ff778fc1f3a84a11e8b3565ed4bc14f323772ac6c52f308ad73f84',
    'enter_contract_clause_guard': 'b914be86d37bf7a5f3af571b59864178c949ba4cfda23b6eefe31c6db6365ed8',
    'enter_contract_clause': '5cc5475769f3b81041fa714b60785eb31a399256d74ee6348ce5ccade596eeeb',
    'prepass': '28963f2c2887d9c70fc93989b82662278bc93e088f6d11193ea4afce24c4d44a',
    'holder_value': '784077431a3c5440fa0afc5666c0bbfd64ad4481223ba6234c7cd6f352a2b992',
    'holder_assign': '2fb6cf6541b0a7370a14f9fe2517048fc9047c1b782c0fb844b2fd9f2d051531',
    'kept': '6fa585b264ce6fffbf0f081e1df4146556cd838554f5bf96e091781482c96ef4',
    'kept_address': '195324ca8469e7d06cbe333bdc5c01f09c426b1587416462e5b877fe0fbe140a',
    'exit_contract_clause': 'f0eb06ee1ba044517390e0ba6b584615c5a9e2a3effbf77e8c9784d3287c5bcc',
    'guard_drop': 'ca817021dc77d41ca47556ef0c28b1833e28da5a8b5da4904b35cd0c6f4fb510',
    'codegen_assert_hook': '2b39192a7b16a0b2e3b9d8f8da7d477e04e7c9b5ab4d3837dbfd0b8db2a35ffd',
    'codegen_never_return_intrinsic': '96fd4b03189606db072330c03354891b236801d90192bd0b7d17aa129b91bb95',
    'has_explicit_tail_call': '53b1a43a4b97282e6af14a99ccbe0f7ab3a3af0ee2e62094b90107e017c08736',
    'is_panic_function': '4974758852d8fee1faed239b1a8183da15e8ce11b358d80676654f4bfdb5ed4e',
    'intrinsic_fallback': '07fcb051f902805568095651e777da09f5721a7fa899294b24e2a14a3d52a605',
    'uses_kani_model': '8bba469d48cad4ad15976f98b06bbd718fec6a04a477e735aaf752606ce87156',
    'assert_arm': '612523a500d48be959704b3d67a825dd5856000445909b11e145f1ff6a334a59',
    'unsupported_lowering': '3a0ac676704fb5985bb1ada36520637b2445591dcf16ad60c546630d1b912986',
    'successors': '69e476a96ac720c4737caca88a81c075c3ee0605004b92b4796d598a610b3ced',
    # What rule 23's list and its readers rely on.
    'checks_contract_permitting_panics': '68fb6046a1a2c32c15e3d16b277f4d521a97c592fbc724be910a4d61094a6e69',
    'determine_failed_properties': '2780b6d43107ae9367f7418af8ee94bc815833a170c57437df9fc83209d49df5',
    'codegen_panic': 'd48108ef45e2b4d604a8078f2e6ea2918b36a10a106c81163fc04c303ca772ae',
    'PropertyClass': 'cb767d4825a843c80f4f613f6ea6ecb4427065c0a49ac0e8cf4e8c89f990ae75',
    # Rule 27: the clauses that mention a value the rules read, and whole texts they rely on.
    # The ungated conjunction without `!stub.owner_loops` (the lift of loops with contracts).
    'mentions panic_not_failure': 'ee6401939ec9a225a31912117fed346e15bcebd5e3c5df48ec9768a97ea2a6d0',
    'mentions panic_cut': 'b4f048fd826c3111745ebdf83235f13b81a19313c2a7b55569f70a0b24735bc5',
    'mentions loop_panic_cut': '3c3399372737ad65b9c0fd6645ba75a9e4df15be1e9ce31f1d4286054e68887e',
    'mentions loop_effects': '5b00c755c681dbac1768881108ee342b9195ae2f9421da16d9906f47db6b6e28',
    'mentions fp_clause_effect': 'ca319ea0fbe2c5e080849906ec91fe8c3864fb20afa507c4137d58a0e10791ce',
    'mentions should_panic': '292c2a3007c9213b7c3815fd5aa2f1ebfbccf2bb7890c64e0a936f47d3c65b2c',
    'mentions Panic': 'f3cc8936f6a23cf483a8f0cbc8c5239bcada86df64f82c81be33c357806a9b26',
    'group_by_stubs': 'b55a1afc1572e00d705eee16a231dc86e93cba902b11594c200935dfdd7182a1',
    'scan': '6987d957aacbadb82f93912d60a741b63a7e5a5b5d5422e0f16cabef65b04456',
    'rvalue_is_local': 'e66f870064e27055139b5a7e4de5f489a65dc408f9740cdfecc48a552c07a89c',
    'ClauseFrame': '340b522dfd6f075dd1f8129ffb637cdfdfc6413cb06a42d46d637598d6ce4d18',
    'impl ClauseFrame': 'e0c0f085fcfc86c5529126cabd580ef8ce7a689c9f474e5842daa2db57040ee0',
    # Rule 28: the proof's caller at read-only bytes, and the read-only set.
    'watched_fp_enter': '592314ed59ee6b6fdbbfc3aad68d246990534173bfe8ad2057415df87a7e28c8',
    'watched_aliasing_initialize': '82da792c0a01bd0f36da8f9d707ab74bd4086baceb92ef1267b171cc9f6852bd',
    'codegen_read_only_object_fn': 'ad5c4b1cce134190125239dd35e6a91c131776e111bb58d2d318a30189918365',
    'mentions TRACKED_READ_ONLY': 'b8450a67093a79b042512dade9fd6679b4853760c8d3d857a6d725c6abc3b498',
    'mentions read_only_globals': '7e984a64b79e18afbea4004372e85d8053852a1a3aa3a0880d64f2747bd6ae35',
    # Rule 29: every write and deallocation of read-only memory is reported.
    'aliasing_access_bytes': '350bac3fa129286e15671293a5ef747b04eefdcb810bcde2ede2a6cd3f0cd179',
    'aliasing_dealloc': 'ac428c1f9dbb2a7b8a9e710a73c05ed17b39bf12ea2f105e3d46d3d98d6c804b',
    'read_only_write': '6b71ef8aa7ecc57ea8a3791766b48be564429a866f1e75790a561a6038d0bc45',
    'watched_aliasing_access_bytes': '13f61970cb41e9c1834761290d5add947c1501028b1881f3469be49d4ae3c76b',
    'watched_aliasing_dealloc': '2e2b3c2eecd9b413608cf9c69c189b4e88522df28c028358f32bec459d2913ac',
    'watched_fp_event': 'e8be2f9f5e54781a57366ad344b07d162fef59f0a228ec02391554d8843e68c6',
    'declare_read_only_object_fn': '3c1975d6ee30e5aad40865e7ac223aaec9c9fa46fac7f9cfdcdd8459e034c757',
    'insert_read_only_check': 'ba33c633bf473e14c8122f402329bd72af1dbd122c1911a154fa1bdeaba570cf',
    'ReadOnlyObject hook': '4c5a263eb8fd60806694c705dd8a061ffc1971106d6447115ca106790f6b9ea4',
    'mentions is_read_only_object': '5d8ebfdd08d4265fd60799a35b09487702fe470fcd2f12c13c94e072e97d8dd2',
    'dealloc_arm': '515aedc3945781b90d0a953585c88f0997fca2cf8bc7b3fa52c244cb50bc91c0',
    'mentions ACCESS_READ_ONLY': '8228e89c4322fe09be23da235ffcdc4622bc2056a636efb5860c716c4601875d',
    'intrinsic_accesses': 'f3bfa695321cf53b11af346569e6c72398e852bf3af4c7803b6891fc3995356f',
}


# The places in Kani's codegen that give a failure the class `Panic` (rule 23).
PANIC_CLASS_USES = 9

# The places in Kani's compiler that give a property a class that the driver does not count as a
# failure (rule 27): a panic (with `should_panic` and `--prove-safety-only`), a cover, a coverage
# check and a reachability check. The footprints' covers are two: the proof's own, and the cover
# after the havoc of the statics that the driver's record of a proof requires.
NON_FAILURE_CLASS_USES = {'Panic': 9, 'Cover': 3, 'CodeCoverage': 3, 'ReachabilityCheck': 4,
                          'AliasingFootprintCover': 2}

# The one list of the ways in which a panic ends an execution without a failure (rule 23), and the
# rules that read it: the panic shortcut, the loop-contract rule and the footprint gate.
R_PANIC_NOT_FAILURE = '{ if !queries.args().ub_check.contains(&ExtraChecks::Aliasing) { return None; } if queries.args().prove_safety_only { return Some(PanicNotFailure::SafetyOnly); } unit.harnesses.iter().find_map(|harness| harness_panic_not_failure(tcx, queries, *harness)) }'
R_HARNESS_PANIC_NOT_FAILURE = '{ if !queries.args().ub_check.contains(&ExtraChecks::Aliasing) { None } else if !harness .def .tool_attrs(&["kanitool".to_string(), "should_panic".to_string()]) .is_empty() { Some(PanicNotFailure::ShouldPanic) } else if checks_contract_permitting_panics(tcx, queries, harness) { Some(PanicNotFailure::PermittedPanic) } else { None } }'
R_LOOP_CONTRACT_MESSAGE = '{ match self { PanicNotFailure::ShouldPanic => MSG_LOOP_CONTRACT_SHOULD_PANIC, PanicNotFailure::PermittedPanic => MSG_LOOP_CONTRACT_PERMITTED_PANIC, PanicNotFailure::SafetyOnly => MSG_LOOP_CONTRACT_SAFETY_ONLY, } }'
R_PANIC_SHORTCUT = '{ queries.args().ub_check.contains(&ExtraChecks::Aliasing) && panic_not_failure.is_none() && unit.stubs.is_empty() && unit.harnesses.iter().all(|harness| { harness .def .tool_attrs(&["kanitool".to_string(), "stub_verified".to_string()]) .is_empty() }) }'

# Where the predicate checks an enum's tag (rule 22): the layout's first scalar, at offset 0.
R_TAG_RANGE = '{ let first = match &shape.value_repr { ValueRepr::Scalar(first) | ValueRepr::ScalarPair { a: first, .. } => Some(first), _ => None, }; let at_zero = matches!(&shape.fields, FieldsShape::Arbitrary { offsets } if offsets.get(tag_field).is_some_and(|offset| offset.bytes() == 0)); match first { Some(Scalar::Initialized { value, valid_range }) if at_zero && first == Some(tag) => { let bits = primitive_size(*value, &MachineInfo::target()).bits() as u64; (bits != 0 && bits <= 128).then_some((bits, *valid_range)) } _ => None, } }'

# The exact set (rule 22), arm by arm: the code of `validity_exact` and `enum_validity_exact` before
# their `match`, and each arm of it, in order. Each arm says which types of its kind the valid-value
# predicate tells exactly; their docs give the reasons.
VE_PRELUDE = (
    "{ use rustc_middle::ty::TyKind as K; if depth > 16 { return false; } let internal = "
    "rustc_internal::internal(tcx, ty); let typing_env = TypingEnv::fully_monomorphized(); let stable = "
    "|field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| { "
    "rustc_internal::stable(tcx.normalize_erasing_regions(typing_env, field_ty)) }; let thin = |pointee: "
    "rustc_middle::ty::Ty<'tcx>| { rustc_internal::stable(pointee).layout().is_ok_and(|layout| "
    "layout.shape().is_sized()) || (lengths && matches!(pointee.kind(), K::Slice(_) | K::Str)) }; "
    "let inhabited = |pointee: rustc_middle::ty::Ty<'tcx>| { "
    "tcx.layout_of(typing_env.as_query_input(pointee)) .is_ok_and(|layout| !layout.is_uninhabited()) }; "
    "match internal.kind() {")
VE_ARMS = [
    ('scalars', 'K::Bool | K::Char | K::Int(_) | K::Uint(_) | K::Float(_) => true,'),
    ('thin raw pointers', 'K::RawPtr(pointee, _) => thin(pointee),'),
    ('thin references, to an inhabited type only', 'K::Ref(_, pointee, _) => thin(pointee) && inhabited(pointee),'),
    ('function pointers', 'K::FnPtr(..) => true,'),
    ('pattern types', 'K::Pat(base, _) => match base.kind() { K::Int(_) | K::Uint(_) => true, '
                      'K::RawPtr(pointee, _) => thin(pointee), _ => false, },'),
    ('arrays', 'K::Array(elem, _) => { validity_exact(tcx, stable(Unnormalized::new(elem)), depth + 1, '
               'lengths) }'),
    ('tuples', 'K::Tuple(fields) => fields .iter() .all(|field| validity_exact(tcx, '
               'stable(Unnormalized::new(field)), depth + 1, lengths)),'),
    ('closures', 'K::Closure(_, args) => { args.as_closure().upvar_tys().iter().all(|field| { '
                 'validity_exact(tcx, stable(Unnormalized::new(field)), depth + 1, lengths) }) }'),
    ('unions', 'K::Adt(def, _) if def.is_union() => true,'),
    ('structs, transparent wrappers included, and a Box to an inhabited type only',
     'K::Adt(def, args) if def.is_struct() => { (!def.is_box() || inhabited(args.type_at(0))) && '
     'def.all_fields().all(|field| { validity_exact(tcx, stable(field.ty(tcx, args)), depth + 1, lengths) '
     '}) }'),
    ('enums', 'K::Adt(def, args) if def.is_enum() => { enum_validity_exact(tcx, ty, def, args, depth, '
              'lengths) }'),
    ('every other kind (uninhabited, unsized, dyn, function items, coroutines)',
     'K::Adt(..) | K::Never | K::FnDef(..) | K::Str | K::Slice(_) | K::Dynamic(..) | K::Foreign(_) | '
     'K::CoroutineClosure(..) | K::Coroutine(..) | K::CoroutineWitness(..) | K::UnsafeBinder(_) | '
     'K::View(..) | K::Alias(..) | K::Param(_) | K::Bound(..) | K::Placeholder(_) | K::Infer(_) | '
     'K::Error(_) => false,'),
]
EVE_PRELUDE = (
    '{ let typing_env = TypingEnv::fully_monomorphized(); let field_exact = |field: '
    '&rustc_middle::ty::FieldDef| { let field_ty = '
    'rustc_internal::stable(tcx.normalize_erasing_regions(typing_env, field.ty(tcx, args))); '
    'validity_exact(tcx, field_ty, depth + 1, lengths) }; let Ok(layout) = ty.layout() else { return '
    'false }; let shape = layout.shape(); match &shape.variants {')
EVE_ARMS = [
    ('enums without variants', 'VariantsShape::Empty => false,'),
    ('one variant without a stored tag',
     'VariantsShape::Single { index } => { def.repr().int.is_none() && !def.repr().c() && '
     'def.variants().iter_enumerated().all(|(variant_index, variant)| { variant_index.as_usize() != '
     'index.to_index() || variant.fields.iter().all(field_exact) }) }'),
    ('niche-encoded enums',
     'VariantsShape::Multiple { tag, tag_encoding: TagEncoding::Niche { untagged_variant, niche_variants, niche_start }, tag_field, .. } => { let untagged = untagged_variant.to_index(); let niche = niche_variants.start().to_index()..=niche_variants.end().to_index(); let Some((bits, range)) = tag_range(&shape, tag, *tag_field) else { return false }; let mask = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 }; let payload = def.variants().iter_enumerated().find_map(|(variant_index, variant)| { (variant_index.as_usize() == untagged).then_some(variant) }); let payload_range = payload.and_then(|variant| { let sized: Vec<_> = variant .fields .iter() .filter_map(|field| { let field_ty = rustc_internal::stable( tcx.normalize_erasing_regions(typing_env, field.ty(tcx, args)), ); field_ty.layout().ok().map(|layout| layout.shape()) }) .filter(|shape| shape.size.bytes() != 0) .collect(); match sized.as_slice() { [field] => match field.value_repr { ValueRepr::Scalar(Scalar::Initialized { valid_range, .. }) => { Some(valid_range) } _ => None, }, _ => None, } }); let Some(payload_range) = payload_range else { return false }; let count = (*niche.end() as u128).wrapping_sub(*niche.start() as u128) + 1; let offset = |value: u128| value.wrapping_sub(range.start) & mask; let span = offset(range.end); let (p_lo, p_hi) = (offset(payload_range.start), offset(payload_range.end)); let (n_lo, n_hi) = (offset(*niche_start), offset(niche_start.wrapping_add(count - 1))); let fills = p_lo <= p_hi && n_lo <= n_hi && p_hi <= span && n_hi <= span && (p_hi < n_lo || n_hi < p_lo) && (p_hi - p_lo + 1).checked_add(n_hi - n_lo + 1) == span.checked_add(1) && n_hi - n_lo + 1 == count; matches!(shape.value_repr, ValueRepr::Scalar(_)) && fills && !niche.contains(&untagged) && def.variants().iter_enumerated().all(|(variant_index, variant)| { if variant_index.as_usize() == untagged { variant.fields.iter().all(field_exact) } else { variant.fields.is_empty() } }) }'),
    ('directly tagged enums',
     'VariantsShape::Multiple { tag, tag_encoding: TagEncoding::Direct, tag_field, .. } => { let Some((bits, range)) = tag_range(&shape, tag, *tag_field) else { return false }; let mask = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 }; let values: HashSet<u128> = def.discriminants(tcx).map(|(_, discr)| discr.val & mask).collect(); let span = range.end.wrapping_sub(range.start) & mask; span < u128::MAX && values.iter().all(|value| value.wrapping_sub(range.start) & mask <= span) && values.len() as u128 == span + 1 && def.variants().iter().all(|variant| variant.fields.iter().all(field_exact)) }'),
]


def functions(text):
    """(name, body) of every `fn` in `text`, by brace matching (comments and strings skipped)."""
    out = []
    for m in re.finditer(r'\bfn\s+([A-Za-z_][A-Za-z0-9_]*)', text):
        i = text.find('{', m.end())
        semi = text.find(';', m.end())
        if i < 0 or (0 <= semi < i):
            continue
        out.append((m.group(1), text[i:block_end(text, i) + 1]))
    return out


def block_end(text, i):
    """The index of the brace that closes the one at `i` (comments and strings skipped)."""
    depth, j = 0, i
    while j < len(text):
        c = text[j]
        if text.startswith('//', j):
            j = text.find('\n', j)
            if j < 0:
                return len(text) - 1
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
                return j
        j += 1
    return len(text) - 1


def code_depth(text, k):
    """The depth of braces at index `k` of `text` (comments and strings skipped)."""
    depth, j = 0, 0
    while j < k:
        if text.startswith('//', j):
            j = text.find('\n', j)
            if j < 0 or j >= k:
                break
            continue
        c = text[j]
        if c == '"':
            j += 1
            while j < k and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
        elif c == '{':
            depth += 1
        elif c == '}':
            depth -= 1
        j += 1
    return depth


def code(body):
    """The body without comments, with whitespace collapsed."""
    return re.sub(r'\s+', ' ', re.sub(r'//[^\n]*', '', body)).strip()


def block_after(text, start):
    """The code of the block that the first `{` at or after `start` opens, or None."""
    i = text.find('{', start)
    if i < 0:
        return None
    return code(text[i:block_end(text, i) + 1])


def one(fns, name, errors, where):
    bodies = fns.get(name, [])
    if len(bodies) != 1:
        errors.append(f'{where}: {len(bodies)} functions named {name}, not one')
        return None
    return code(bodies[0])


def mentions(c, name):
    """Each clause of the code `c` that mentions the word `name`, in order: the text between the
    `;`, `{`, `}` or `,` before the mention and the one after it, so that a new binding, read or
    write of the name, or an edit next to one, changes the list."""
    out = []
    for m in re.finditer(r'\b' + re.escape(name) + r'\b', c):
        a = max(c.rfind(ch, 0, m.start()) for ch in ';{},') + 1
        ends = [k for k in (c.find(ch, m.end()) for ch in ';{},') if k >= 0]
        out.append(c[a:(min(ends) if ends else len(c) - 1) + 1].strip())
    return out


def in_order(c, parts):
    """Whether the strings `parts` occur in `c` in this order, without overlapping."""
    i = 0
    for p in parts:
        j = c.find(p, i)
        if j < 0:
            return False
        i = j + len(p)
    return True


def main(root):
    errors = []
    read = lambda rel: open(os.path.join(root, rel)).read()
    ca_text, fp_text = read(CA), read(FP)
    ca, fp = code(ca_text), code(fp_text)
    ca_fns, fp_fns = {}, {}
    for text, fns in ((ca_text, ca_fns), (fp_text, fp_fns)):
        for name, body in functions(text):
            fns.setdefault(name, []).append(body)

    # 1. The placement check's lowering.
    m = ca_text.find('if let Some(window) = self.fp.stub_args {')
    lowering = block_after(ca_text, m) if m >= 0 else None
    unknown = ('Action::FpArg { tag: TagValue::Const(UNKNOWN_TAG), ptr: None, generated: false, '
               'align: 1, }')
    if lowering is None or ca_text.count('if let Some(window) = self.fp.stub_args {') != 1:
        errors.append('check_aliasing.rs: no single lowering of the placement check')
    elif not in_order(lowering, [
            'self.insert(body, Action::FpArgsBegin, &mut source, InsertPosition::Before);',
            'for local in 1..=body.arg_count() { let ty = body.locals()[local].ty; '
            'for path in self.flat_paths(ty) {',
            'self.insert( body, Action::FpArg { tag, ptr, generated, align }, &mut source, '
            'InsertPosition::Before, );',
            'for stored in self.stored_pointers(body, &Place::from(local), ty, &path) { '
            'let action = match stored { Some((tag, ptr, align)) => { if let Some(valid) = '
            'self.fp_input_valid(body, &ptr, 0) { self.insert(body, valid, &mut source, '
            'InsertPosition::Before); } Action::FpArg { tag, ptr: Some(ptr), generated: false, align } '
            '} None => ' + unknown + ', }; '
            'self.insert(body, action, &mut source, InsertPosition::Before); } }',
            'let word_paths = if self.pass.footprints_ungated { self.prov_paths(ty) } else { '
            'vec![] }; for path in word_paths {',
            'None => { self.insert( body, ' + unknown + ', &mut source, '
            'InsertPosition::Before, ); continue; }',
            'if !self.flat_paths_complete(ty) || (self.pass.footprints_ungated && '
            '!self.prov_complete(ty, false)) { self.insert( body, ' + unknown,
            'self.insert(body, Action::FpArgsEnd { window }, &mut source, '
            'InsertPosition::Before);']):
        errors.append('check_aliasing.rs: the placement check\'s lowering does not visit every '
                      'argument, path, stored pointer and word, or does not count an incomplete '
                      'argument as unknown')
    elif re.search(r'\.(take|skip|filter|step_by)\(', lowering.split('let word_paths')[0]
                   .split('for local in 1..=body.arg_count()')[1].replace(
                       '.filter(|(_, guard)| guard.is_empty())', '')):
        errors.append('check_aliasing.rs: the placement check\'s lowering drops paths or stored '
                      'pointers')

    # 2. `watched_fp_arg` counts every pointer into the tracked object.
    arg = one(fp_fns, 'watched_fp_arg', errors, 'aliasing_footprint.rs')
    if arg is not None:
        returns = re.findall(r'\breturn\b', arg)
        if len(returns) != 3 or not in_order(arg, [
                'if wfp_calls!(spec) != 0 { return; }',
                'if thin.is_null() || super::mem::pointer_object(thin) != s.tracked_object_id { return; }',
                'let size = match super::mem::checked_size_of_raw(ptr) { Some(size) => size, '
                'None => { f.a_unknown = true; return; } };',
                'f.a_count = core::intrinsics::saturating_add(f.a_count, 1); '
                'f.a_generated = f.a_generated & generated;',
                'f.a_known = f.a_known & (tag <= 0xE0);']):
            errors.append('aliasing_footprint.rs: watched_fp_arg does not count every pointer '
                          'into the tracked object')
    # The extent check skips the same null pointers, and no other pointer before it records the
    # pointer's object.
    ext = one(fp_fns, 'watched_fp_extent_arg', errors, 'aliasing_footprint.rs')
    if ext is not None and not in_order(ext, [
            '{ if wfp_calls!(spec) != 0 { return; } let f = wfp!(); if !f.e_begun { return; } '
            'let thin = ptr as *const u8; if thin.is_null() { return; } '
            'let obj = super::mem::pointer_object(thin);',
            'if obj != wfp_m!().tracked_object_id { return; }']):
        errors.append('aliasing_footprint.rs: watched_fp_extent_arg skips other pointers than the '
                      'placement check')

    # 3. The placement and extent checks' ends.
    end = one(fp_fns, 'watched_fp_args_end', errors, 'aliasing_footprint.rs')
    if end is not None and not in_order(end, [
            'if wfp_calls!(spec) != 0 { return false; }',
            'let generated = (window != 0) & f.a_generated & f.a_aligned & (f.a_align <= 16) & '
            '(needed <= window);',
            'let known = !f.a_unknown & f.a_known;',
            'f.covered = known & ((f.a_count <= 1) | generated);']):
        errors.append('aliasing_footprint.rs: watched_fp_args_end covers placements beyond one '
                      'known pointer or a generated window')
    ext = one(fp_fns, 'watched_fp_extent_end', errors, 'aliasing_footprint.rs')
    if ext is not None and not in_order(ext, [
            'if !f.e_any { f.e_ok = (f.a_count == 0) & !f.e_hidden & '
            '!fp_extent_two_groups(f); return; }',
            'let alone = f.e_count == 1;',
            'f.e_ok = (f.e_count != 0) & (f.e_count == f.a_count) & !f.e_hidden & '
            '!fp_extent_two_groups(f) & f.e_aligned & inside & (alone | placed); }']):
        errors.append('aliasing_footprint.rs: watched_fp_extent_end does not ask its count to be '
                      'the placement check\'s, or drops a condition')

    # 4. The gate's expression.
    gate = one(fp_fns, 'watched_fp_gate_ok', errors, 'aliasing_footprint.rs')
    if gate is not None and not in_order(gate, [
            'let f = wfp!();',
            'let fragment = !f.exposed_before_stub & !wfp_m!().exposed_values;',
            'let fragment = fragment & !f.loop_havocked;',
            'let fragment = fragment & !fp_past_loop_head();',
            'let outside_proof = f.depth == 0;',
            '(wfp_calls!(spec) == 0) & ungated & f.covered & f.e_ok & fragment & outside_proof }']):
        errors.append('aliasing_footprint.rs: the gate\'s expression is not the whole fragment, '
                      'placement, extent and depth')
    elif gate is not None and len(re.findall(r'let fragment =', gate)) != 3:
        errors.append('aliasing_footprint.rs: the gate\'s fragment has another definition')
    head = one(fp_fns, 'fp_past_loop_head', errors, 'aliasing_footprint.rs')
    if head is not None and head != '{ unsafe { WATCHED_PAST_LOOP_HEAD } }':
        errors.append('aliasing_footprint.rs: fp_past_loop_head does not read the loop head flag')

    # 5. The proof's separate check.
    sep = one(fp_fns, 'watched_fp_sep', errors, 'aliasing_footprint.rs')
    if sep is not None and (len(re.findall(r'\breturn\b', sep)) != 2 or not in_order(sep, [
            '{ let f = wfp!(); if (ptr as *const u8).is_null() { return; } '
            'if f.sep_n as usize >= FP_MAX_SEP { f.sep_ok = false; return; }',
            'if fp_sep_seen(&f.sep_objs, f.sep_n, obj) { f.sep_ok = false; }',
            'if super::mem::is_global_object(obj) { f.sep_ok = false; }',
            'match super::mem::checked_size_of_raw(ptr) { Some(size) => f.sep_size[k] = size, '
            'None => f.sep_ok = false, }',
            'f.sep_n = f.sep_n + 1;'])):
        errors.append('aliasing_footprint.rs: watched_fp_sep accepts two pointers into one object, '
                      'a pointer into a global, or an unknown size, or skips a pointer other than '
                      'the null one')
    tight = one(fp_fns, 'fp_sep_tight', errors, 'aliasing_footprint.rs')
    if tight is not None and tight != (
            '{ if k >= f.sep_n as usize { return true; } let obj = f.sep_objs[k]; let size = '
            'f.sep_size[k]; let slot = fp_x_slot(f, obj); let end = if (slot < FP_MAX_SEP) && '
            '(f.x_end[slot] > size) { f.x_end[slot] } else { size }; if end == 0 { return false; '
            '} let thin = f.sep_ptrs[k] as *const (); '
            '(super::mem::pointer_offset(f.sep_ptrs[k]) == 0) & unsafe { '
            'super::mem::is_allocated(thin, end) } & !unsafe { super::mem::is_allocated(thin, '
            'core::intrinsics::saturating_add(end, 1)) } }'):
        errors.append('aliasing_footprint.rs: fp_sep_tight is not the tight extent, or holds for an '
                      'empty pointee')
    sep_end = one(fp_fns, 'watched_fp_sep_end', errors, 'aliasing_footprint.rs')
    if sep_end is not None and sep_end != \
            '{ (status == 1) & (wfp_calls!(spec) == 0) & wfp!().sep_ok }':
        errors.append('aliasing_footprint.rs: watched_fp_sep_end is not the separate check')
    own = one(fp_fns, 'watched_fp_sep_own', errors, 'aliasing_footprint.rs')
    if own is not None and own != '{ wfp!().g_in == 0 }':
        errors.append('aliasing_footprint.rs: watched_fp_sep_own is not "no generated pointer in '
                      'the buffer"')

    # 6. The cover that the separate case must not satisfy, and the driver's use of it.
    m = ca_text.find('Action::FpProofReturned => {')
    ret = block_after(ca_text, m) if m >= 0 else None
    if ret is None or not in_order(ret, [
            'let top = body.insert_binary_op(BinOp::Eq, status, one, source, position);',
            'Operand::Copy(Place::from(self.fp_sep.unwrap())),',
            'let tight_model = self.model(KaniModel::WatchedFpSepTight, vec![]);',
            'kani_metadata::FOOTPRINT_PROOF_SEPARATE_COVER_PREFIX',
            'Rvalue::UnaryOp(UnOp::Not, Operand::Copy(Place::from(separate))),',
            'Operand::Copy(Place::from(top)),',
            'Operand::Copy(Place::from(self.fp_sep_own.unwrap())),',
            'kani_metadata::FOOTPRINT_PROOF_NOT_SEPARATE_COVER_PREFIX']):
        errors.append('check_aliasing.rs: the proof\'s return does not cover an execution with the '
                      'harness\'s own pointers that the separate check fails for')
    m = ca_text.find('Action::FpSepEnd => {')
    sep_low = block_after(ca_text, m) if m >= 0 else None
    if sep_low is None or not in_order(sep_low, [
            'self.model(KaniModel::WatchedFpSepEnd, vec![]);',
            'Place::from(self.fp_sep.unwrap()),',
            'self.model(KaniModel::WatchedFpSepOwn, vec![]);',
            'Place::from(self.fp_sep_own.unwrap()),']):
        errors.append('check_aliasing.rs: the separate check\'s end does not take whether the '
                      'pointers are the harness\'s own')
    runner = code(read(RUNNER))
    if not in_order(runner, [
            'all_separate: footprint_covers_never_satisfied( &result.result, '
            'kani_metadata::FOOTPRINT_PROOF_NOT_SEPARATE_COVER_PREFIX, ),',
            '&& record.generated.contains_key(&instance) && record.returned.contains_key(&instance) '
            '&& record.separate.contains_key(&instance) && record.all_separate.contains(&instance)']):
        errors.append('harness_runner.rs: the separate case does not ask that no execution with the '
                      'harness\'s own pointers fails the separate check')
    never = re.search(r'fn footprint_covers_never_satisfied\([^)]*\)[^{]*', read(RUNNER))
    if never is None:
        errors.append('harness_runner.rs: no footprint_covers_never_satisfied')
    else:
        body = code(read(RUNNER)[never.end():block_end(read(RUNNER), never.end()) + 1])
        if not in_order(body, [
                'let unsatisfied = matches!(property.status, CheckStatus::Unsatisfiable | '
                'CheckStatus::Unreachable);',
                '*never.entry(name.to_string()).or_insert(true) &= unsatisfied;',
                'never.into_iter().filter(|(_, never)| *never)']):
            errors.append('harness_runner.rs: footprint_covers_never_satisfied counts a cover that '
                          'may be satisfied')

    # 7. Every assignment into memory reaches the escape bit; unions are unknown.
    m = ca_text.find('                if stores_tags {\n')
    stores = ca_text[m:block_end(ca_text, ca_text.find('{', m)) + 1] if m >= 0 else ''
    call = stores.find('self.store_tags_seen(lhs, lhs_ty, tags, seen, &mut after);')
    depth = code_depth(stores, call) if call >= 0 else -1
    if ca.count('let stores_tags = self.is_memory(lhs) && self.is_sized(lhs_ty);') != 1 or \
            ca_text.count('                if stores_tags {\n') != 1 or depth != 1 or \
            re.search(r'\breturn\b|\)\?', code(stores[:call])):
        errors.append('check_aliasing.rs: an assignment into memory of a sized value may skip '
                      'store_tags')
    st = one(ca_fns, 'store_tags_seen', errors, 'check_aliasing.rs')
    if st is not None and 'if !seen { self.escape_actions(place, ty, frame, after); }' not in st:
        errors.append('check_aliasing.rs: store_tags does not reach the escape bit')
    epc = one(ca_fns, 'escape_paths_complete', errors, 'check_aliasing.rs')
    if epc is not None and epc != '{ self.prov_complete(ty, false) }':
        errors.append('check_aliasing.rs: the escape bit\'s walk counts a union\'s bytes as listed')

    # 8. `paths_complete` lists every kind.
    pc = one(ca_fns, 'paths_complete', errors, 'check_aliasing.rs')
    if pc is not None:
        match = pc[pc.find('match internal.kind() {'):]
        arms = re.findall(r'\bK::([A-Za-z]+)', match)
        if re.search(r'(^|[{,] )_ =>', match) or sorted(set(arms)) != sorted(TY_KINDS):
            errors.append('check_aliasing.rs: paths_complete does not list every kind of type '
                          'without a wildcard arm')
        leaves = re.search(r'((?:K::[A-Za-z]+(?:\([^)]*\))? \| )*K::[A-Za-z]+(?:\([^)]*\))?) => '
                           r'true,', match)
        if leaves is None or sorted(re.findall(r'K::([A-Za-z]+)', leaves.group(1))) != \
                sorted(POINTER_FREE) or len(re.findall(r'=> true,', match)) != 1:
            errors.append('check_aliasing.rs: paths_complete counts a kind that may hold a pointer '
                          'as complete')

    # 9. The clause walk.
    walk = one(ca_fns, 'stub_clause_effects', errors, 'check_aliasing.rs')
    if walk is not None and not in_order(walk, [
            'StatementKind::Assign(place, _) | StatementKind::SetDiscriminant { place, .. } => { '
            'if !frame.write_is_local(place) { return true; } }',
            'StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(copy)) if '
            '!frame.operand_is_local(&copy.dst) => { return true; }',
            'TerminatorKind::Call { func, args, destination, .. } => { if '
            '!frame.write_is_local(destination) { return true; } let Some(RigidTy::FnDef(def, '
            'fn_args)) = func.ty(body.locals()).ok().and_then(|ty| ty.kind().rigid().cloned()) '
            'else { return true; };',
            'Ok(KaniFunction::Hook(KaniHook::Assume)) => return true,',
            'Ok(KaniFunction::Hook(hook)) => { if clause_hook_pure(hook) { continue; } return '
            'true; } Ok(KaniFunction::Intrinsic(intrinsic)) => { if '
            'clause_intrinsic_pure(intrinsic) { continue; } return true; }',
            'TerminatorKind::InlineAsm { .. } => return true,',
            'if callee.is_foreign_item() { return true; }',
            'if !matches!( callee.kind, InstanceKind::Item | InstanceKind::Shim | InstanceKind::Intrinsic ) '
            '{ return true; }',
            'let Some(callee_body) = callee.body() else { return true }; '
            'work.push((callee_body, callee_mask, false));']):
        errors.append('check_aliasing.rs: the clause walk takes a write, a call through a pointer, '
                      'an assumption, inline assembly, a hook, a foreign function or a function '
                      'without a body as free of effects')
    if walk is not None and not in_order(walk, [
            'if let Some(intrinsic) = def.as_intrinsic() { let Some(fallback) = intrinsic_fallback(def, '
            '&fn_args) else { return true; }; if fallback.is_none() { if '
            '!NON_WRITING_INTRINSICS.contains(&intrinsic.fn_name().as_str()) && '
            'args.iter().enumerate().any(|(index, arg)| { arg.ty(body.locals()).is_ok_and(is_pointer) '
            '&& local_args & (1u64 << index.min(63)) == 0 }) { return true; } continue; } }',
            'Ok(KaniFunction::Model(KaniModel::AssumePostcondition)) => { if root && '
            'from_kani_macros(tcx, span) { continue; } return true; }',
            'Ok(KaniFunction::Hook(KaniHook::AnyRaw)) => continue, '
            'Ok(KaniFunction::Model(KaniModel::Any)) => { if ty.is_some_and(|ty| havoc_complete(tcx, '
            'ty, false, 0)) { continue; } return true; }',
            'KaniIntrinsic::AnyModifies | KaniIntrinsic::WriteAny, ), ) => { if root && '
            'from_kani_macros(tcx, span) && ty.is_some_and(|ty| havoc_complete(tcx, ty, false, 0)) { '
            'continue; } return true; }',
            'Ok(KaniFunction::Model(KaniModel::WriteAnyRaw)) => { if root && from_kani_macros(tcx, '
            'span) { continue; } return true; } Ok(KaniFunction::Model(KaniModel::WriteAnyStr)) => '
            'return true,',
            'let Ok(callee) = Instance::resolve(def, &fn_args) else { return true }; if '
            'is_loop_contract_register_fn(callee) { return true; } (callee, local_args) }',
            'TerminatorKind::Drop { place, .. } => { let Ok(ty) = place.ty(body.locals()) else { '
            'return true }; let mask = if frame.write_is_local(place) { 1 } else { 0 }; '
            '(Instance::resolve_drop_in_place(ty), mask) }',
            'if !visited.insert((callee.mangled_name(), callee_mask)) { continue; } if visited.len() > '
            'LIMIT { return true; } if has_explicit_tail_call(tcx, callee) { return true; }']):
        errors.append('check_aliasing.rs: the clause walk takes an intrinsic, a havoc, an '
                      'assumption of postconditions, an unresolved callee, a loop with a contract, '
                      'drop glue, a tail call or its limit as free of effects')
    if walk is not None:
        kinds = {}
        for enum, listed in (('StatementKind', STATEMENT_KINDS), ('TerminatorKind', TERMINATOR_KINDS)):
            kinds[enum] = sorted(set(re.findall(enum + r'::([A-Za-z]+)', walk)))
            if kinds[enum] != sorted(listed):
                errors.append(f'check_aliasing.rs: the clause walk does not list every {enum}')
        if walk.count('_ =>') != 1 or 'Ok(KaniFunction::Intrinsic(intrinsic)) => { if ' \
                'clause_intrinsic_pure(intrinsic) { continue; } return true; } _ => {} }' not in walk:
            errors.append('check_aliasing.rs: the clause walk has a wildcard arm other than the '
                          'one that walks ordinary functions')
    reg = one(ca_fns, 'is_loop_contract_register_fn', errors, 'check_aliasing.rs')
    if reg is not None and reg != ('{ let InstanceKind::Item = instance.kind else { return false }; '
                                   'crate::kani_middle::attributes::fn_marker(instance.def).as_deref() '
                                   '== Some("kani_register_loop_contract") }'):
        errors.append('check_aliasing.rs: is_loop_contract_register_fn does not recognize the '
                      'register of a loop\'s contract')
    m = re.search(r'const NON_WRITING_INTRINSICS: &\[&str\] = &\[(.*?)\];', ca_text, re.S)
    if m is None or re.findall(r'"([a-z_]+)"', m.group(1)) != NON_WRITING:
        errors.append('check_aliasing.rs: NON_WRITING_INTRINSICS is not the reviewed list')
    frame_new = ca_text.find('impl ClauseFrame {')
    cf = block_after(ca_text, frame_new) if frame_new >= 0 else None
    if cf is None or not in_order(cf, [
            'if let Rvalue::Ref(_, _, taken) | Rvalue::AddressOf(_, taken) = rvalue && !taken '
            '.projection .iter() .any(|elem| matches!(elem, ProjectionElem::Deref)) { '
            'external.insert(taken.local); }',
            'if let TerminatorKind::Call { destination, .. } = &block.terminator.kind && '
            'destination.projection.is_empty() { external.insert(destination.local); }',
            'let mut local: HashSet<Local> = (1..=arg_count) .filter(|arg| args_mask & (1u64 << (arg - '
            '1).min(63)) != 0 && !external.contains(arg)) .collect();',
            'assigned.keys().copied().filter(|l| *l > arg_count && !external.contains(l)).collect();']):
        errors.append('check_aliasing.rs: the clause walk\'s frames keep a call\'s destination or a '
                      'local whose address is taken')
    pil = one(ca_fns, 'place_is_local', errors, 'check_aliasing.rs')
    if pil is not None and 'match (derefs.next(), derefs.next()) { (None, _) => true, (Some(0), None) ' \
            '=> local.contains(&place.local), _ => false, }' not in pil:
        errors.append('check_aliasing.rs: place_is_local takes a place with a later or a second '
                      'dereference as local')
    kf = read(os.path.join('kani-compiler', 'src', 'kani_middle', 'kani_functions.rs'))
    for fn_name, enum, effects in [
            ('clause_hook_pure', 'KaniHook', ['Assume', 'ClauseWrite', 'ContractAssume',
                                              'SliceValidityAssume', 'InitContracts',
                                              'AliasingShadowDecl', 'AliasingShadowSet',
                                              'HavocStatics']),
            ('clause_intrinsic_pure', 'KaniIntrinsic', ['AnyModifies', 'WriteAny',
                                                        'AutomaticHarness'])]:
        m = re.search(r'pub enum ' + enum + r' \{(.*?)\n\}', kf, re.S)
        variants = re.findall(r'^\s*([A-Z][A-Za-z]+),', m.group(1), re.M) if m else []
        body = one(ca_fns, fn_name, errors, 'check_aliasing.rs')
        if body is None:
            continue
        arms = re.findall(r'((?:' + enum + r'::[A-Za-z]+ \| )*' + enum + r'::[A-Za-z]+) => '
                          r'(true|\{ false \}|false)', body)
        pure = [v for a, r in arms if r == 'true' for v in re.findall(enum + r'::([A-Za-z]+)', a)]
        eff = [v for a, r in arms if r != 'true' for v in re.findall(enum + r'::([A-Za-z]+)', a)]
        if not variants or sorted(pure + eff) != sorted(variants) or len(arms) != 2 or \
                '_ =>' in body or sorted(eff) != sorted(effects):
            errors.append(f'check_aliasing.rs: {fn_name} does not list every {enum} once, without a '
                          f'wildcard, with exactly {", ".join(effects)} as effects')

    # 10. A harness's start runs once per execution.
    al = read(os.path.join('library', 'kani_core', 'src', 'aliasing.rs'))
    al_fns = {}
    for name, body in functions(al):
        al_fns.setdefault(name, []).append(body)
    start = one(al_fns, 'aliasing_run_start', errors, 'aliasing.rs')
    if start is not None and not in_order(start, [
            'if unsafe { RUN_STARTED } { super::unsupported(', '); } unsafe { RUN_STARTED = true }; }']):
        errors.append('aliasing.rs: aliasing_run_start does not fail where the start already ran')
    if not re.search(r'#\[kanitool::fn_marker = "KaniAliasingCallState"\]\s*static mut RUN_STARTED: '
                     r'bool = false;', al) or \
            sorted({n for n, bs in al_fns.items() for b in bs if 'RUN_STARTED =' in code(b)}) != \
            ['aliasing_run_start']:
        errors.append('aliasing.rs: RUN_STARTED is not a checks\' static that only its start sets')
    m = ca_text.find('        if is_harness {\n            // Once per execution')
    harness = block_after(ca_text, m) if m >= 0 else None
    if harness is None or not in_order(harness, [
            'let start = self.model(KaniModel::AliasingRunStart, vec![]); let ret = '
            'unit_place(body, span); body.insert_call(&start, &mut source, '
            'InsertPosition::Before, vec![], ret); let init = '
            'self.model(KaniModel::AliasingInitialize, vec![]);']) or \
            ca.count('KaniModel::AliasingInitialize, vec![]') != 1:
        errors.append('check_aliasing.rs: a harness\'s entry does not check that its start runs '
                      'once before the initialization')

    # 11. The loop head's flag.
    wa = read(os.path.join('library', 'kani_core', 'src', 'aliasing_watched.rs'))
    wa_fns = {}
    for name, body in functions(wa):
        wa_fns.setdefault(name, []).append(body)
    mark = one(wa_fns, 'watched_mark_past_loop_head', errors, 'aliasing_watched.rs')
    lh = one(wa_fns, 'watched_aliasing_loop_head', errors, 'aliasing_watched.rs')
    if mark != '{ unsafe { WATCHED_PAST_LOOP_HEAD = true }; }' or lh is None or \
            'super::assume(ok); watched_mark_past_loop_head();' not in lh or \
            sorted({n for n, bs in wa_fns.items() for b in bs
                    if 'WATCHED_PAST_LOOP_HEAD = true' in code(b)}) != ['watched_mark_past_loop_head']:
        errors.append('aliasing_watched.rs: the head of a loop with a contract does not set the flag '
                      'that the gate reads')
    if not in_order(ca, [
            'match entry_masks { Some(masks) => actions.push(Action::FpLoopSetMasks { common: masks }), '
            'None => actions.push(roots), } actions.push(Action::LoopHead { snapshot, common, outer: '
            'outer_loops.get(&head).copied(), }); if let Some(carried) = carried {']) or \
            ca.count('Action::LoopHead {') != 2:
        errors.append('check_aliasing.rs: the head of a loop with a contract is not emitted for every '
                      'such loop')

    # 12. The proof's separate check.
    m = ca_text.find('            self.insert(body, Action::FpSepBegin, &mut source, '
                     'InsertPosition::Before);')
    sepl = block_after(ca_text, ca_text.rfind('if self.fp_status.is_some() {', 0, m)) if m >= 0 \
        else None
    unknown_sep = 'Action::FpSep { ptr: None },'
    if sepl is None or not in_order(sepl, [
            'self.insert(body, Action::FpSepBegin, &mut source, InsertPosition::Before);',
            'for local in 1..=body.arg_count() { let ty = body.locals()[local].ty; for path in '
            'self.flat_paths(ty) { let ptr = self .path_place_from(&Place::from(local), ty, &path) '
            '.filter(|(_, guard)| guard.is_empty()) .map(|(place, _)| place) .filter(|place| { '
            'place .ty(body.locals()) .ok() .is_some_and(|ty| '
            'ty.kind().builtin_deref(true).is_some()) }); self.insert(body, Action::FpSep { ptr }, '
            '&mut source, InsertPosition::Before); for stored in self.stored_pointers(body, '
            '&Place::from(local), ty, &path) { let ptr = stored.map(|(_, ptr, _)| ptr); '
            'self.insert( body, Action::FpSep { ptr }, &mut source, InsertPosition::Before, ); } } '
            'if !self.flat_paths_complete(ty) { self.insert( body, ' + unknown_sep,
            'self.insert(body, Action::FpSepEnd, &mut source, InsertPosition::Before);']):
        errors.append('check_aliasing.rs: the separate check does not run for every argument path, '
                      'stored pointer and incomplete argument')
    m = ca_text.find('            Action::FpSep { ptr } => {')
    seplow = block_after(ca_text, m + len('            Action::FpSep { ptr } =>')) if m >= 0 \
        else None
    if seplow is None or not seplow.startswith(
            '{ let ret = unit_place(body, span); let Some(ptr) = ptr else { let model = '
            'self.model(KaniModel::WatchedFpSepUnknown, vec![]); body.insert_call(&model, '
            'source, position, vec![], ret); return; };'):
        errors.append('check_aliasing.rs: an unknown pointer of the separate check is not lowered '
                      'to its failure')
    su = one(fp_fns, 'watched_fp_sep_unknown', errors, 'aliasing_footprint.rs')
    if su is not None and su != '{ wfp!().sep_ok = false; }':
        errors.append('aliasing_footprint.rs: an unknown pointer does not fail the separate check')

    # 13. `extern` statics in the initial data.
    hk = read(os.path.join('kani-compiler', 'src', 'codegen_cprover_gotoc', 'overrides',
                           'hooks.rs'))
    gen = re.search(r'pub fn codegen_idata_points_into_fn\(&mut self\) \{', hk)
    g = code(hk[gen.start():block_end(hk, gen.end() - 1) + 1]) if gen else ''
    if not in_order(g, [
            '.filter(|(_, sym)| { sym.is_extern && sym.is_static_lifetime && !sym.is_type && '
            '!sym.is_macro && !sym.is_parameter && !sym.typ.is_code() })',
            'for (name, typ) in externs { let global = object(Expr::symbol_expression(name, '
            'typ).with_location(loc).address_of()); stmts.push(Stmt::if_then_else( '
            'src_obj.clone().eq(global), Stmt::ret(Some(Expr::c_true()), loc), None, loc, )); }',
            'stmts.push(Stmt::ret(Some(Expr::c_false()), loc));']):
        errors.append('hooks.rs: idata_points_into does not count an extern static as pointing into '
                      'every object')

    # 14. The driver's record.
    if not in_order(runner, [
            'weakened = self.footprint_run_weakened(project);',
            'user_stubbed = !harness.attributes.stubs.is_empty(); for proof in '
            '&harness.footprint_proofs { match known.get(&proof.mangled_name) { Some(record) if '
            'record.should_panic => panicking.push(proof), Some(record) if record.status == '
            'VerificationStatus::Success => {} _ => unproved.push(proof), } }',
            'record.status == VerificationStatus::Success && !record.should_panic && '
            'record.static_havoc && record.below_one.contains(&instance) && '
            'record.generated.contains_key(&instance)',
            'record.status == VerificationStatus::Success && !record.should_panic && '
            'record.static_havoc && record.below_one.contains(&instance) && '
            'record.placed.get(&instance).is_some_and(|n| *n >= size)',
            'if !unproved.is_empty() || !panicking.is_empty() || !uncovered.is_empty() || '
            '!ungenerated.is_empty() || weakened.is_some() || user_stubbed { result.status = '
            'VerificationStatus::Failure;']):
        errors.append('harness_runner.rs: the record of footprint proofs lets a harness rely on an '
                      'unverified or `should_panic` proof, on `#[kani::stub]` or on a weakened run')
    weak = re.search(r'fn footprint_run_weakened\(&self, project: &Project\) -> Option<String> \{',
                     read(RUNNER))
    w = block_after(read(RUNNER), weak.end() - 1) if weak else None
    if w is None or not in_order(w, [
            'if *no_default_checks || *no_memory_safety_checks || *no_overflow_checks || '
            '*no_undefined_function_checks { let flag = [',
            'return Some(format!("this run turned off checks (`{flag}`)")); }',
            'if *no_unwinding_checks { return Some(',
            'if *prove_safety_only { return Some(',
            'if !c_lib.is_empty() || *coverage || *ignore_global_asm || *no_assert_contracts { let '
            'flag = [',
            'return Some(format!("this run uses an option that drops code or checks (`{flag}`)")); }',
            'if *synthesize_loop_contracts { return Some(',
            'unstable_features.iter().find(|feature| !footprint_feature_keeps_checks(**feature))',
            'if let Some(arg) = cbmc_arg_outside_allowlist(cbmc_args) { return Some(']):
        errors.append('harness_runner.rs: footprint_run_weakened lets a weakened run rely on '
                      'footprint stubs')

    # 15. The stub's value havocs and the checks of values.
    vc = one(ca_fns, 'value_checks', errors, 'check_aliasing.rs')
    if vc is not None and vc != ('{ let checks = &queries.args().ub_check; ValueChecks { valid: '
                                 'checks.contains(&ExtraChecks::Validity), uninit: '
                                 'checks.contains(&ExtraChecks::Uninit), } }'):
        errors.append('check_aliasing.rs: value_checks does not read the checks of values')
    tmod = code(read(os.path.join('kani-compiler', 'src', 'kani_middle', 'transform', 'mod.rs')))
    if 'value_checks: check_aliasing::value_checks(queries),' not in tmod or \
            'stub.havoc_complete = stub_havoc_complete(tcx, &body, self.value_checks);' not in ca:
        errors.append('check_aliasing.rs: the stub\'s havocs are not judged with the run\'s checks '
                      'of values')
    shc = one(ca_fns, 'stub_havoc_complete', errors, 'check_aliasing.rs')
    # The whole arm lists, so that a model dropped from an arm, an arm inserted before the others
    # or an early return fails the check.
    if shc is not None and shc != STUB_HAVOC_COMPLETE:
        errors.append('check_aliasing.rs: stub_havoc_complete is not the reviewed arm list: a '
                      'modifies target asks every byte pattern, in every mode, the result every value '
                      'without valid-value checks, and none counts with initialization checks')
    hc = one(ca_fns, 'havoc_complete', errors, 'check_aliasing.rs')
    if hc is not None and hc != HAVOC_COMPLETE:
        errors.append('check_aliasing.rs: havoc_complete is not the reviewed arm list: with '
                      '`any_bytes`, only integers and floats, and tuples, arrays and slices of them')
    # The havocs the contract pass puts in a replacement are those stub_havoc_complete lists.
    cp = read(os.path.join('kani-compiler', 'src', 'kani_middle', 'transform', 'contracts.rs'))
    gets = re.findall(r'kani_fns\.get\(&(Kani(?:Model|Intrinsic|Hook)::[A-Za-z]+)\.into\(\)\)', cp)
    if sorted(gets) != sorted(['KaniModel::Any', 'KaniIntrinsic::AnyModifies', 'KaniIntrinsic::WriteAny',
                               'KaniModel::WriteAnySlim', 'KaniModel::WriteAnyRaw',
                               'KaniModel::WriteAnySlice', 'KaniModel::WriteAnyStr',
                               'KaniHook::AnyRaw']):
        errors.append('contracts.rs: the contract pass puts a havoc in a replacement that '
                      'stub_havoc_complete does not list')

    # 16. The inputs' values.
    fiv = one(ca_fns, 'fp_input_valid', errors, 'check_aliasing.rs')
    if fiv is not None and fiv != (
            '{ let ptr_ty = ptr.ty(body.locals()).ok()?; let pointee = '
            'ptr_ty.kind().builtin_deref(true)?.ty; let unknown = Action::FpArg { tag: '
            'TagValue::Const(UNKNOWN_TAG), ptr: None, generated: false, align: 1, }; let size = pointee '
            '.layout() .ok() .filter(|layout| layout.shape().is_sized()) .map(|layout| '
            'layout.shape().size.bytes() as u64); let Some(size) = size else { let free = '
            'havoc_complete(self.tcx, pointee, true, 0) || matches!(pointee.kind().rigid(), '
            'Some(RigidTy::Str)); return if free { None } else { Some(unknown) }; }; match '
            'value_check(self.tcx, pointee, false) { ValueCheck::None => None, _ if '
            'ptr_ty.kind().is_raw_ptr() && size <= window => None, ValueCheck::Exact => '
            'Some(Action::FpArgValid { ptr: ptr.clone() }), ValueCheck::Unknown => Some(unknown), } }'):
        errors.append('check_aliasing.rs: fp_input_valid skips an input whose bytes the proof did not '
                      'cover, or an unsized one')
    if lowering is None or not in_order(lowering, [
            'let window_ptrs = (1..=body.arg_count()) .filter(|local| { let ty = body.locals()[*local].ty; '
            'generated_pointer(ty) && ty.kind().builtin_deref(true).is_some_and(|deref| { '
            'deref.ty.layout().is_ok_and(|layout| { layout.shape().size.bytes() as u64 <= window }) && '
            'value_check(self.tcx, deref.ty, false) != ValueCheck::None }) }) .count(); let exempt = if '
            'window_ptrs == 1 { window } else { 0 };',
            'let valid = ptr.as_ref().and_then(|ptr| { self.fp_input_valid(body, ptr, if generated { '
            'exempt } else { 0 }) });',
            'self.insert( body, Action::FpArg { tag, ptr, generated, align }, &mut source, '
            'InsertPosition::Before, ); for check in valid.into_iter().chain(length) { self.insert(body, '
            'check, &mut source, InsertPosition::Before); }',
            'Some((tag, ptr, align)) => { if let Some(valid) = self.fp_input_valid(body, &ptr, 0) { '
            'self.insert(body, valid, &mut source, InsertPosition::Before); }']) or \
            lowering.count('fp_input_valid(') != 2:
        errors.append('check_aliasing.rs: an argument pointer or a stored pointer of a stubbed call '
                      'gets no check of its pointee\'s value, or the window exempts more than one pointer')
    m = ca_text.find('            Action::FpArgValid { ptr } => {')
    avl = block_after(ca_text, m + len('            Action::FpArgValid { ptr } =>')) if m >= 0 else None
    if avl is None or 'let model = self.model(KaniModel::WatchedFpArgValid, vec![pointee]); let ret = ' \
            'unit_place(body, span); body.insert_call(&model, source, position, vec![ptr], ret);' not in avl:
        errors.append('check_aliasing.rs: the check of an input\'s value is not lowered to its model')
    av = one(fp_fns, 'watched_fp_arg_valid', errors, 'aliasing_footprint.rs')
    if av is not None and av != (
            '{ if wfp_calls!(spec) != 0 { return; } if !unsafe { super::mem::is_allocated(ptr as *const '
            '(), core::mem::size_of::<T>()) } { wfp!().a_unknown = true; return; } aliasing_spec(true); '
            'let valid = unsafe { super::mem::has_valid_value(ptr) }; aliasing_spec(false); if !valid { '
            'wfp!().a_unknown = true; } }'):
        errors.append('aliasing_footprint.rs: an input that holds no value of its type, or that the '
                      'call cannot read, does not make the placement unknown')
    if '&& self.pass.panic_not_failure.is_none() && !self.pass.value_checks.uninit && phase == 5' not in ca:
        errors.append('check_aliasing.rs: a stub passes its gate with initialization checks')

    # 17. Loop contracts whose clauses have an effect, and loop contracts under should_panic.
    if 'let loop_effects = loop_contract_effects(self.tcx, body);' not in ca or \
            'if loop_effects { let msg = MSG_LOOP_CONTRACT_EFFECT.to_string(); self.insert(body, ' \
            'Action::Unsupported { msg }, &mut source, InsertPosition::Before); }' not in ca:
        errors.append('check_aliasing.rs: a function with a loop whose contract has an effect does '
                      'not fail closed at its entry')
    if 'let loop_panic_cut = self.pass.panic_not_failure.filter(|_| ' \
            'loop_contract_present(self.tcx, body));' not in ca or \
            'if let Some(reason) = loop_panic_cut { let msg = reason.loop_contract_message().to_string(); ' \
            'self.insert(body, Action::Unsupported { msg }, &mut source, InsertPosition::Before); }' \
            not in ca:
        errors.append('check_aliasing.rs: a function with a loop contract does not fail closed at its '
                      'entry in a unit where a panic may end an execution without a failure')
    lcp = one(ca_fns, 'loop_contract_present', errors, 'check_aliasing.rs')
    if lcp is not None and lcp != (
            '{ use crate::kani_middle::clause_exits::{CLAUSE_KINDS, START}; '
            'body.blocks().iter().any(|block| { let TerminatorKind::Call { func, args, .. } = '
            '&block.terminator.kind else { return false }; let Some((def, _)) = fn_def(body, func) else '
            '{ return false }; match KaniAttributes::for_def_id(tcx, def.def_id()).fn_marker() { '
            'Some(marker) if marker.as_str() == "kani_register_loop_contract" => true, Some(marker) if '
            'marker.as_str() == START => match args.first() { Some(Operand::Constant(constant)) => { '
            'constant.const_.eval_target_usize().is_ok_and(|id| id % CLAUSE_KINDS != 0) } _ => true, }, '
            '_ => false, } }) }'):
        errors.append('check_aliasing.rs: loop_contract_present misses a loop contract')
    for name in ('loop_contract_effects', 'region_effects', 'clause_call_effects'):
        body_code = one(ca_fns, name, errors, 'check_aliasing.rs')
        if body_code is not None and hashlib.sha256(body_code.encode()).hexdigest() != DIGESTS[name]:
            errors.append(f'check_aliasing.rs: {name} is not the reviewed text (its digest differs)')
    ce_text = read(CE)
    ce_fns = {}
    for name, fbody in functions(ce_text):
        ce_fns.setdefault(name, []).append(fbody)
    succ = one(ce_fns, 'successors', errors, 'clause_exits.rs')
    if succ is not None and hashlib.sha256(succ.encode()).hexdigest() != DIGESTS['successors']:
        errors.append('clause_exits.rs: successors is not the reviewed text (its digest differs)')
    ce_code = code(ce_text)
    for const in ('pub(crate) const START: &str = "kani_clause_start";',
                  'pub(crate) const END: &str = "kani_clause_end";',
                  'pub(crate) const CLAUSE_KINDS: u64 = 8;'):
        if const not in ce_code:
            errors.append(f'clause_exits.rs: the constant `{const}` is not the reviewed one')
    iap = one(ca_fns, 'is_alias_predicate', errors, 'check_aliasing.rs')
    if iap is not None and iap != (
            '{ let Ok(ty) = func.ty(locals) else { return false }; let TyKind::RigidTy(RigidTy::FnDef(def, '
            '_)) = ty.kind() else { return false }; matches!( KaniFunction::try_from(def), '
            'Ok(KaniFunction::Model( KaniModel::AliasUsableRd | KaniModel::AliasUsableWr | '
            'KaniModel::AliasOnPath | KaniModel::AliasAbove | KaniModel::AliasKnown )) ) }'):
        errors.append('check_aliasing.rs: is_alias_predicate takes a function other than the '
                      'predicates of kani::alias as one')

    # 18. The values of a range's elements.
    frv = one(ca_fns, 'fp_range_valid', errors, 'check_aliasing.rs')
    if frv is not None and frv != (
            '{ if !self.pass.footprints_ungated || !matches!(unit, 1 | 2) { return None; } let elem_ty = '
            'match pointee.kind().rigid() { Some(RigidTy::Array(elem, _) | RigidTy::Slice(elem)) => '
            '*elem, Some(RigidTy::Str) => return None, _ => pointee, }; match value_check(self.tcx, '
            'elem_ty, false) { ValueCheck::None => None, ValueCheck::Exact => Some(Action::FpRangeValid '
            '{ ptr: ptr.clone(), pointee, elem_ty, lo: lo.clone(), hi: hi.clone(), unit, }), '
            'ValueCheck::Unknown => Some(Action::FpRangeUnknown), } }'):
        errors.append('check_aliasing.rs: fp_range_valid skips a range whose elements the proof did '
                      'not cover byte by byte')
    if 'let valid = (phase == 1) .then(|| self.fp_range_valid(&ptr, pointee, &args[1], &args[2], ' \
            'unit)) .flatten();' not in ca or \
            'source: source as u8, generated, }; std::iter::once(item).chain(valid).collect() }' not in ca:
        errors.append('check_aliasing.rs: a stub\'s placement item gets no check of its range\'s values')
    m = ca_text.find('            Action::FpRangeValid { ptr, pointee, elem_ty, lo, hi, unit } => {')
    rvl = block_after(ca_text, m + 60) if m >= 0 else None
    if rvl is None or not in_order(rvl, [
            'CastKind::Transmute, Operand::Copy(ptr), Ty::new_ptr(pointee, Mutability::Not),',
            'let base = body.insert_ptr_cast( Operand::Move(Place::from(raw)), elem_ty,',
            'let args = vec![ Operand::Move(Place::from(base)), as_copy(lo), as_copy(hi), '
            'body.new_uint_operand(unit as u128, UintTy::U8, span), ]; let model = '
            'self.model(KaniModel::WatchedFpRangeValid, vec![elem_ty]);']):
        errors.append('check_aliasing.rs: the check of a range\'s values is not lowered to its model')
    if 'Action::FpRangeUnknown => { let model = self.model(KaniModel::WatchedFpRangeUnknown, vec![]); ' \
            'let ret = unit_place(body, span); body.insert_call(&model, source, position, vec![], ret); }' \
            not in ca:
        errors.append('check_aliasing.rs: a range whose values the checks cannot tell is not lowered')
    for name, text in (('watched_fp_range_valid', R_RANGE_VALID), ('watched_fp_range_unknown',
                                                                    R_RANGE_UNKNOWN)):
        got = one(fp_fns, name, errors, 'aliasing_footprint.rs')
        if got is not None and got != text:
            errors.append(f'aliasing_footprint.rs: {name} leaves a placement covered whose range '
                          'holds no value of its type, or that the checks cannot tell')
    covers = [n for n, bodies in fp_fns.items() for b in bodies if '.covered = ' in code(b)]
    if sorted(covers) != sorted(['watched_fp_args_begin', 'watched_fp_args_end', 'watched_fp_range_valid',
                                 'watched_fp_range_unknown']):
        errors.append('aliasing_footprint.rs: the placement\'s cover is set outside the placement '
                      'check and the checks of a range\'s values')

    # 19. Which types the checks of values can tell (`value_check`): pinned whole, with the predicate
    # it relies on (`ty_validity_per_offset` and its helpers, in check_values.rs).
    vc = one(ca_fns, 'value_check', errors, 'check_aliasing.rs')
    if vc is not None and vc != (
            '{ if !ty.layout().is_ok_and(|layout| layout.shape().is_sized()) || !validity_exact(tcx, ty, '
            '0, lengths) || holds_fn_pointer(tcx, ty, 0) { return ValueCheck::Unknown; } match '
            'crate::kani_middle::transform::check_values::ty_validity_per_offset( tcx, '
            '&MachineInfo::target(), ty, 0, ) { Ok(reqs) if reqs.is_empty() => ValueCheck::None, Ok(_) '
            '=> ValueCheck::Exact, Err(_) => ValueCheck::Unknown, } }'):
        errors.append('check_aliasing.rs: value_check relies on the predicate for a type it does not '
                      'tell exactly')
    for name in ('validity_exact', 'enum_validity_exact'):
        body_code = one(ca_fns, name, errors, 'check_aliasing.rs')
        if body_code is not None and hashlib.sha256(body_code.encode()).hexdigest() != DIGESTS[name]:
            errors.append(f'check_aliasing.rs: {name} is not the reviewed list of exact types '
                          '(its digest differs)')
    cv_text = read(CV)
    cv_fns = {}
    for name, fbody in functions(cv_text):
        cv_fns.setdefault(name, []).append(fbody)
    for name in ('ty_validity_per_offset', 'try_from_ty', 'niche_payload_is_single_range', 'build_limits'):
        body_code = one(cv_fns, name, errors, 'check_values.rs')
        if body_code is not None and hashlib.sha256(body_code.encode()).hexdigest() != DIGESTS[name]:
            errors.append(f'check_values.rs: {name} is not the reviewed predicate (its digest differs): '
                          'check which types value_check counts as exact against it')
    ki_fns = {}
    for name, fbody in functions(read(KI)):
        ki_fns.setdefault(name, []).append(fbody)
    vvb = one(ki_fns, 'valid_value_body', errors, 'kani_intrinsics.rs')
    if vvb is not None and hashlib.sha256(vvb.encode()).hexdigest() != DIGESTS['valid_value_body']:
        errors.append('kani_intrinsics.rs: valid_value_body is not the reviewed generator of the '
                      'predicate (its digest differs)')
    if ca.count('value_check(') != 7:
        errors.append('check_aliasing.rs: a check of values does not go through value_check')

    # 20. By-value arguments and the lengths of slice references.
    for name, text in (('fp_value_valid', R_VALUE_VALID), ('fp_len_valid', R_LEN_VALID)):
        got = one(ca_fns, name, errors, 'check_aliasing.rs')
        if got is not None and got != text:
            errors.append(f'check_aliasing.rs: {name} skips an argument value or a slice length')
    if lowering is None or not in_order(lowering, [
            'let length = ptr.as_ref().and_then(|ptr| self.fp_len_valid(body, ty, &path, ptr));',
            'if let Some(check) = self.fp_value_valid(local, ty) { self.insert(body, check, &mut source, '
            'InsertPosition::Before); }']):
        errors.append('check_aliasing.rs: a stubbed call\'s argument value or slice length is not checked')
    for needle in ('Action::FpArgValueValid { local } => { let ty = body.locals()[local].ty; let raw = '
                   'body.insert_assignment( Rvalue::AddressOf(RawPtrKind::Const, Place::from(local)), '
                   'source, position, ); let model = self.model(KaniModel::WatchedFpArgValid, vec![ty]);',
                   'Action::FpArgLenValid { ptr, elem } => { let len = body.insert_assignment( '
                   'Rvalue::UnaryOp(UnOp::PtrMetadata, Operand::Copy(ptr)), source, position, ); let model = '
                   'self.model(KaniModel::WatchedFpLenValid, vec![]);'):
        if needle not in ca:
            errors.append('check_aliasing.rs: an argument\'s value or length check is not lowered to '
                          'its model')
    lv = one(fp_fns, 'watched_fp_len_valid', errors, 'aliasing_footprint.rs')
    if lv is not None and lv != (
            '{ if wfp_calls!(spec) != 0 { return; } let (bytes, overflow) = '
            'core::intrinsics::mul_with_overflow(len, elem); if overflow | (bytes > isize::MAX as usize) '
            '{ wfp!().a_unknown = true; } }'):
        errors.append('aliasing_footprint.rs: a slice reference longer than isize::MAX bytes does not '
                      'make the placement unknown')

    # 21. Results.
    if 'if self.fp.target && self.pass.footprints_ungated && value_check(self.tcx, ' \
            'body.locals()[0].ty, false) == ValueCheck::Exact { before.push(Action::FpResultValid); }' \
            not in ca or \
            'Action::FpResultValid => { let ty = body.locals()[0].ty; let raw = body.insert_assignment( ' \
            'Rvalue::AddressOf(RawPtrKind::Const, Place::from(0)), source, position, ); let model = ' \
            'self.model(KaniModel::WatchedFpResultValid, vec![ty]);' not in ca:
        errors.append('check_aliasing.rs: the proof does not check its result\'s value')
    rsv = one(fp_fns, 'watched_fp_result_valid', errors, 'aliasing_footprint.rs')
    if rsv is not None and rsv != (
            '{ if wfp_calls!(spec) != 0 { return; } aliasing_spec(true); let valid = unsafe { '
            'super::mem::has_valid_value(ptr) }; aliasing_spec(false); '
            'super::safety_check_no_assume(valid, MSG_FP_RESULT_INVALID); }'):
        errors.append('aliasing_footprint.rs: a proof whose function returns no value of its type does '
                      'not fail')

    tr = one(ca_fns, 'tag_range', errors, 'check_aliasing.rs')
    if tr is not None and tr != R_TAG_RANGE:
        errors.append('check_aliasing.rs: tag_range takes a tag that the valid-value predicate does not check, or '
                      'assumes where the tag is')
    # 22. The exact set, arm by arm (`VE_ARMS`, `EVE_ARMS`): the types whose values the checks rely on
    # the valid-value predicate for. A changed arm widens or narrows the set, and is reviewed against
    # the predicate (rule 19 pins it) before its text here changes.
    for name, prelude, arms in (('validity_exact', VE_PRELUDE, VE_ARMS),
                                ('enum_validity_exact', EVE_PRELUDE, EVE_ARMS)):
        got = one(ca_fns, name, errors, 'check_aliasing.rs')
        if got is None:
            continue
        if not got.startswith(prelude):
            errors.append(f'check_aliasing.rs: {name} changes what it reads before its arms')
            continue
        rest = got[len(prelude):].strip()
        for arm, text in arms:
            if not rest.startswith(text):
                errors.append(f'check_aliasing.rs: {name} changes its arm for {arm}, or adds one before it')
                break
            rest = rest[len(text):].strip()
        else:
            if rest != '} }':
                errors.append(f'check_aliasing.rs: {name} has an arm past the reviewed ones')

    # 23. The ways in which a panic ends an execution without a failure: one list
    # (`panic_not_failure`), computed once per unit, which every rule of the aliasing checks that
    # relies on panics being failures reads (the panic shortcut, the loop-contract rule, the
    # footprint gate, and the walk of a footprint proof's clauses, rule 24; the clauses of function
    # contracts rely on them too, and do not read it), and the places that make a panic no failure,
    # by digest, so that a new way fails here until the list is reviewed against it.
    for name, text in (('panic_not_failure', R_PANIC_NOT_FAILURE),
                       ('harness_panic_not_failure', R_HARNESS_PANIC_NOT_FAILURE),
                       ('loop_contract_message', R_LOOP_CONTRACT_MESSAGE),
                       ('panic_shortcut_enabled', R_PANIC_SHORTCUT)):
        got = one(ca_fns, name, errors, 'check_aliasing.rs')
        if got is not None and got != text:
            errors.append(f'check_aliasing.rs: {name} misses a way in which a panic ends an execution '
                          'without a failure, or a rule that must read them')
    cac = code(ca)
    for needle, count in (('prove_safety_only', 1), ('"should_panic"', 1),
                          ('checks_contract_permitting_panics(', 2), ('panic_not_failure(', 3),
                          ('pub panic_not_failure: Option<PanicNotFailure>,', 1),
                          ('if !self.pass.footprints_ungated || self.pass.panic_not_failure.is_some() {', 1)):
        if cac.count(needle) != count:
            errors.append(f'check_aliasing.rs: `{needle}` is read {cac.count(needle)} times, not {count}: '
                          'a way in which a panic ends an execution without a failure is read outside '
                          'panic_not_failure, or a rule does not read it')
    mo = code(read('kani-compiler/src/kani_middle/transform/mod.rs'))
    for needle in ('let panic_not_failure = check_aliasing::panic_not_failure(tcx, queries, unit);',
                   'skip_panic_only: check_aliasing::panic_shortcut_enabled( queries, unit, '
                   'panic_not_failure, ),'):
        if mo.count(needle) != 1:
            errors.append('mod.rs: the panic shortcut and the aliasing pass do not read the one '
                          'panic_not_failure of the unit')
    for path, names in (('kani-compiler/src/codegen_cprover_gotoc/codegen/assert.rs',
                         ('codegen_assert_assume', 'panic_permitted_flag')),
                        ('kani-driver/src/call_cbmc.rs', ('verification_outcome_from_properties',))):
        pfns = {}
        for name, fbody in functions(read(path)):
            pfns.setdefault(name, []).append(fbody)
        for name in names:
            body_code = one(pfns, name, errors, path)
            if body_code is not None and hashlib.sha256(body_code.encode()).hexdigest() != DIGESTS[name]:
                errors.append(f'{path}: {name} is not the reviewed text (its digest differs): check '
                              'panic_not_failure against the ways it makes a panic no failure')

    # 24. A footprint proof whose conditions or ranges may have an effect fails closed: for every
    # body that holds the proof's start (`holds_proof_begin`), the pass computes
    # `footprint_clause_effects` (the code from the proof's mark 0 to its mark 1, by digest) on the
    # body that rustc built, without the instrumentation of the passes before it, or fails closed
    # without one, and, where it holds, puts `Action::Unsupported` at the function's entry; the
    # contract macros put the conditions, ranges and holders (the prepass) between those two marks,
    # which only the proof's closure holds.
    if ca.count('let panic_cut = matches!( self.panic_not_failure, Some(PanicNotFailure::ShouldPanic | '
                'PanicNotFailure::SafetyOnly) ); instrumenter.fp_clause_effect = if !holds_proof_begin(&body) { '
                'None } else { match instance.body().map(MutableBody::from) { None => Some(MSG_FP_CLAUSE_EFFECT), '
                'Some(original) if footprint_clause_effects(tcx, &original) => { Some(MSG_FP_CLAUSE_EFFECT) } '
                'Some(original) if panic_cut && footprint_clause_may_panic(tcx, &original) => { '
                'Some(MSG_FP_CLAUSE_PANIC) } Some(_) => None, } };') != 1:
        errors.append('check_aliasing.rs: a footprint proof whose clauses have an effect, or may panic where '
                      'a panic is no failure, does not fail closed')
    # The field is written once and read once, where the closure starts, as a statement of `run`
    # itself (not under a condition).
    if len(re.findall(r'\bfp_clause_effect\b', ca)) != 4:
        errors.append('check_aliasing.rs: fp_clause_effect is read or written outside the pinned places')
    run_fn = one(ca_fns, 'run', errors, 'check_aliasing.rs')
    ins = 'if let Some(msg) = self.fp_clause_effect { let msg = msg.to_string(); self.insert(body, ' \
          'Action::Unsupported { msg }, &mut source, InsertPosition::Before); }'
    if run_fn is None or run_fn.count(ins) != 1 or code_depth(run_fn, run_fn.find(ins)) != 1:
        errors.append('check_aliasing.rs: the check of a footprint proof\'s clauses is not a statement of '
                      'run where the closure starts')
    if ca.count('9 => {} 8 => {') != 1:
        errors.append('check_aliasing.rs: the mark of the kept pointers is lowered to something')
    hpb = one(ca_fns, 'holds_proof_begin', errors, 'check_aliasing.rs')
    if hpb is not None and hpb != (
            '{ body.blocks().iter().any(|block| match &block.terminator.kind { TerminatorKind::Call { '
            'func, args, .. } => { direct_callee(body, func).is_some_and(|instance| { '
            'KaniFunction::try_from(instance) == Ok(KaniFunction::Model(KaniModel::FootprintMark)) }) '
            '&& args.first().and_then(const_uint) == Some(0) } _ => false, }) }'):
        errors.append('check_aliasing.rs: holds_proof_begin misses the start of a footprint proof')
    for name in ('footprint_clause_effects', 'footprint_clause_regions', 'footprint_clause_may_panic',
                 'clause_may_panic', 'stub_clause_effects'):
        fce = one(ca_fns, name, errors, 'check_aliasing.rs')
        if fce is not None and hashlib.sha256(fce.encode()).hexdigest() != DIGESTS[name]:
            errors.append(f'check_aliasing.rs: {name} is not the reviewed text (its digest differs)')
    # 25. A permitted panic is no cut of the footprint's clauses: a panic while a clause is
    # evaluated is never permitted (`panic_permitted_flag`, by digest above: the flag holds only at
    # clause depth 0), every footprint clause is evaluated in a bracket that raises the depth
    # (`bracket_clause_expr`, `enter_contract_clause_guard`, `enter_contract_clause`, the depth's
    # symbol), and the macros bracket each clause expression of a footprint.
    for path, names in (('library/kani_macros/src/sysroot/contracts/helpers.rs', ('bracket_clause_expr',)),
                        ('library/kani_core/src/lib.rs', ('enter_contract_clause_guard', 'enter_contract_clause')),
                        ('kani-compiler/src/codegen_cprover_gotoc/codegen/assert.rs',
                         ('codegen_fatal_error', 'codegen_assert_assume_false'))):
        pfns = {}
        for name, fbody in functions(read(path)):
            pfns.setdefault(name, []).append(fbody)
        for name in names:
            body_code = one(pfns, name, errors, path)
            if body_code is not None and hashlib.sha256(body_code.encode()).hexdigest() != DIGESTS[name]:
                errors.append(f'{path}: {name} is not the reviewed text (its digest differs)')
    if '#[unsafe(export_name = "__CPROVER_kani_contract_clause_depth")] static mut CONTRACT_CLAUSE_DEPTH: usize = 0;' \
            not in code(read('library/kani_core/src/lib.rs')):
        errors.append('lib.rs: the clause depth is not the symbol that the codegen of a permitted panic reads')
    fpm = code(read('library/kani_macros/src/sysroot/contracts/footprint.rs'))
    for bracketed in ('let value = bracket_clause_expr(in_own_closure(cond));',
                      'let value = bracket_clause_expr(quote!((#lo, #hi)));',
                      'bracket_clause_expr(quote_spanned!(src.span=> {',
                      'let address = bracket_clause_expr(quote!( ::core::ptr::addr_of!((*#arg) #(. #fields)*) ));',
                      'bracket_clause_expr(ret_address(quote!(&#result), path, keep, 0))'):
        if fpm.count(bracketed) != 1:
            errors.append(f'footprint.rs: a clause expression of a footprint is not bracketed: `{bracketed}`')
    # The places that give a failure its class, so that a swap that keeps the count of `Panic` fails
    # here too: the classes of Rust's assertions of the MIR, and of the two assertion hooks.
    st_text = read('kani-compiler/src/codegen_cprover_gotoc/codegen/statement.rs')
    i = st_text.find('let (msg, property_class) = match msg {')
    classes = block_after(st_text, i) if i >= 0 else None
    if classes is None or hashlib.sha256(classes.encode()).hexdigest() != DIGESTS['assert_message_classes']:
        errors.append('statement.rs: the classes of the MIR\'s assertions are not the reviewed ones')
    hk_all = read('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs')
    for key, header in (('hook_assert', 'impl GotocHook for Assert {'),
                        ('hook_panic_assert', 'impl GotocHook for PanicAssert {')):
        i = hk_all.find(header)
        block = block_after(hk_all, i) if i >= 0 else None
        if block is None or hashlib.sha256(block.encode()).hexdigest() != DIGESTS[key]:
            errors.append(f'hooks.rs: the class of `{header}` is not the reviewed one')
    ck_text = read('library/kani_macros/src/sysroot/contracts/check.rs')
    ck = code(ck_text)
    i = ck_text.find('ContractConditionsData::Footprint { footprint } => {')
    # The arm's block: the brace after `=>` (the pattern has one of its own).
    arm = block_after(ck_text, ck_text.find('=> {', i) + 3) if i >= 0 else None
    if arm is None or hashlib.sha256(arm.encode()).hexdigest() != DIGESTS['check_footprint_arm']:
        errors.append('check.rs: the proof\'s check body is not the reviewed one: the footprint\'s '
                      'clauses must lie between marks 0 and 1, and the kept addresses between marks 9 '
                      'and 8 (its digest differs)')
    cfns = {}
    for name, fbody in functions(ck_text):
        cfns.setdefault(name, []).append(fbody)
    aft = one(cfns, 'add_frees_targets', errors, 'check.rs')
    if aft is not None and hashlib.sha256(aft.encode()).hexdigest() != DIGESTS['add_frees_targets']:
        errors.append('check.rs: add_frees_targets is not the reviewed text (its digest differs)')
    marks = {m: sum(code(read(os.path.join('library/kani_macros/src/sysroot/contracts', name))).count(m)
                    for name in os.listdir(os.path.join(root, 'library/kani_macros/src/sysroot/contracts'))
                    if name.endswith('.rs'))
             for m in ('mark(0)', 'mark(1)', 'mark(MARK_KEPT)')}
    if any(count != 1 for count in marks.values()) or \
            'pub const MARK_KEPT: u8 = 9;' not in code(read('library/kani_macros/src/sysroot/contracts/footprint.rs')):
        errors.append(f'contracts: the marks 0, 1 and 9 of the proof occur {marks} times, not once each')

    # 23, what the list and its readers rely on: the scan that finds a contract that permits a
    # panic (`checks_contract_permitting_panics`, whole, and the contract macros' calls of its two
    # setters in the check closure itself, not in a nested closure), the driver's notion of a panic
    # (`determine_failed_properties`, whole), Kani's codegen of a panic (`codegen_panic`, whole),
    # and the class of the fail-closed check: the aliasing pass's check is the `UnsupportedCheck`
    # hook, whose codegen gives every failure the class `UnsupportedConstruct`, which the class
    # names keep apart from `panic` (the `PropertyClass` enum, by digest); and the places that give
    # a failure the class `Panic`, by count, so that a check that becomes a panic fails here.
    for path, names in (('kani-compiler/src/kani_middle/transform/check_aliasing.rs',
                         ('checks_contract_permitting_panics',)),
                        ('kani-driver/src/call_cbmc.rs', ('determine_failed_properties',)),
                        ('kani-compiler/src/codegen_cprover_gotoc/codegen/assert.rs',
                         ('codegen_panic',))):
        pfns = {}
        for name, fbody in functions(read(path)):
            pfns.setdefault(name, []).append(fbody)
        for name in names:
            body_code = one(pfns, name, errors, path)
            if body_code is not None and hashlib.sha256(body_code.encode()).hexdigest() != DIGESTS[name]:
                errors.append(f'{path}: {name} is not the reviewed text (its digest differs): check '
                              'panic_not_failure and the fail-closed checks against it')
    ck = code(read('library/kani_macros/src/sysroot/contracts/check.rs'))
    for setter in ('quote!({ #(#assumes)* let __kani_panics_only_if_prev = '
                   'kani::internal::set_panics_only_if(#cond); #(#rest_of_body)*',
                   'quote!({ #(#assumes)* let __kani_panics_if_cond: bool = #cond; '
                   'let __kani_panics_if_prev = kani::internal::set_panics_if(__kani_panics_if_cond); '
                   '#(#rest_of_body)*'):
        if ck.count(setter) != 1:
            errors.append('check.rs: the check closure does not call the setter of a permitted panic '
                          'itself, where checks_contract_permitting_panics finds it')
    bd = code(read('kani-compiler/src/kani_middle/transform/body.rs'))
    if bd.count('pub fn new_unsupported_check_assert_assume_false(queries: &QueryDb) -> CheckType { '
                'let fn_def = queries.kani_functions()[&KaniHook::UnsupportedCheck.into()]; '
                'CheckType::UnsupportedCheck(Instance::resolve(fn_def, &GenericArgs(vec![])).unwrap()) }') != 1:
        errors.append('body.rs: the fail-closed check is not the UnsupportedCheck hook')
    mo = code(read('kani-compiler/src/kani_middle/transform/mod.rs'))
    if mo.count('let unsupported_check_type = CheckType::new_unsupported_check_assert_assume_false(queries);') != 1:
        errors.append('mod.rs: the passes\' fail-closed check is not the UnsupportedCheck hook')
    hk_text = read('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs')
    i = hk_text.find('impl GotocHook for UnsupportedCheck {')
    hook = block_after(hk_text, i) if i >= 0 else None
    if hook is None or hook.count('PropertyClass::UnsupportedConstruct') != 2 or \
            hook.count('PropertyClass::') != 2:
        errors.append('hooks.rs: the UnsupportedCheck hook does not give its failure the class '
                      'UnsupportedConstruct')
    as_text = read('kani-compiler/src/codegen_cprover_gotoc/codegen/assert.rs')
    i = as_text.find('pub enum PropertyClass {')
    enum = block_after(as_text, i) if i >= 0 else None
    if enum is None or hashlib.sha256(enum.encode()).hexdigest() != DIGESTS['PropertyClass'] or \
            '#[strum(serialize_all = "snake_case")] pub enum PropertyClass {' not in code(as_text):
        errors.append('assert.rs: the names of the property classes are not the reviewed ones')
    panics = 0
    for dirpath, _, files in os.walk(os.path.join(root, 'kani-compiler/src/codegen_cprover_gotoc')):
        for name in files:
            if name.endswith('.rs'):
                panics += len(re.findall(r'\bPropertyClass::Panic\b',
                                         code(open(os.path.join(dirpath, name)).read())))
    if panics != PANIC_CLASS_USES:
        errors.append(f'codegen: the class Panic is given in {panics} places, not {PANIC_CLASS_USES}: '
                      'a check that a panic stands for is absorbed by should_panic and assumed by '
                      '--prove-safety-only')

    # 26. Whole texts that rules 23 to 25 rest on, so that a shadowing line, an unused pinned value,
    # an edit of a helper, a glob import or a guard arm fails here too: the macros' bracketed clause
    # code (`prepass`, `holder_value`, `holder_assign`, `kept`, `kept_address`), the clause depth's
    # exit and the guard's `Drop`, the pass's field of the list, the classes of the assertion hook
    # and of the abort intrinsics, the whole `Assert` arm of the MIR's codegen, the lowering of
    # `Action::Unsupported` (one arm, no guard), and the helpers that the walks rely on
    # (`has_explicit_tail_call`, `is_panic_function`, `intrinsic_fallback`, `uses_kani_model`).
    for path, names in (('library/kani_macros/src/sysroot/contracts/footprint.rs',
                         ('prepass', 'holder_value', 'holder_assign', 'kept', 'kept_address')),
                        ('library/kani_core/src/lib.rs', ('exit_contract_clause',)),
                        ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs', ('codegen_assert_hook',)),
                        ('kani-compiler/src/codegen_cprover_gotoc/codegen/intrinsic.rs',
                         ('codegen_never_return_intrinsic',)),
                        ('kani-compiler/src/kani_middle/mod.rs', ('has_explicit_tail_call', 'is_panic_function')),
                        ('kani-compiler/src/kani_middle/transform/check_aliasing.rs', ('intrinsic_fallback',)),
                        ('kani-compiler/src/intrinsics.rs', ('uses_kani_model',))):
        pfns = {}
        for name, fbody in functions(read(path)):
            pfns.setdefault(name, []).append(fbody)
        for name in names:
            body_code = one(pfns, name, errors, path)
            if body_code is not None and hashlib.sha256(body_code.encode()).hexdigest() != DIGESTS[name]:
                errors.append(f'{path}: {name} is not the reviewed text (its digest differs)')
    lib_text = read('library/kani_core/src/lib.rs')
    i = lib_text.find('impl Drop for ContractClauseGuard {')
    guard_drop = block_after(lib_text, i) if i >= 0 else None
    if guard_drop is None or hashlib.sha256(guard_drop.encode()).hexdigest() != DIGESTS['guard_drop']:
        errors.append('lib.rs: the clause guard\'s Drop is not the reviewed one')
    if code(read('kani-compiler/src/kani_middle/transform/mod.rs')).count(
            'panic_not_failure, value_checks: check_aliasing::value_checks(queries),') != 1:
        errors.append('mod.rs: the aliasing pass does not get the list of the unit as it is')
    st_all = read('kani-compiler/src/codegen_cprover_gotoc/codegen/statement.rs')
    i = st_all.find('TerminatorKind::Assert { cond, expected, msg, target, .. } => {')
    arm = block_after(st_all, st_all.find('=> {', i) + 3) if i >= 0 else None
    if arm is None or hashlib.sha256(arm.encode()).hexdigest() != DIGESTS['assert_arm']:
        errors.append('statement.rs: the codegen of the MIR\'s assertions is not the reviewed one')
    # The reach scan reads an intrinsic's fallback body where Kani runs it.
    for needle in ('let fallback = match def.as_intrinsic() { Some(_) => match intrinsic_fallback(def, &args) { Some(fallback) => fallback, None => return Reach::everything(), }, None => None, }; if let Some(intrinsic) = def.as_intrinsic() && fallback.is_none() {',
                   'let fallback = matches!(instance.kind, InstanceKind::Intrinsic) && !crate::intrinsics::uses_kani_model(&instance); if !matches!(instance.kind, InstanceKind::Item | InstanceKind::Shim) && !fallback { return Reach::everything(); }'):
        if ca.count(needle) != 1:
            errors.append('check_aliasing.rs: the reach scan takes an intrinsic whose fallback body Kani runs as '
                          'backend code')
    if len(re.findall(r'Action::Unsupported \{ msg \} (?:if|=>)', ca)) != 1:
        errors.append('check_aliasing.rs: Action::Unsupported is lowered by more than one arm, or under a guard')
    i = ca_text.find('Action::Unsupported { msg } => {')
    lowering = block_after(ca_text, ca_text.find('=> {', i) + 3) if i >= 0 else None
    if lowering is None or hashlib.sha256(lowering.encode()).hexdigest() != DIGESTS['unsupported_lowering']:
        errors.append('check_aliasing.rs: the lowering of Action::Unsupported is not the reviewed one')

    # 27. Every clause that mentions a value that rules 17, 23 and 24 read, by digest: the unit's
    # list of the ways in which a panic is no failure (`panic_not_failure`) and the values the
    # rules derive from it (`panic_cut`, `loop_panic_cut`), the loop rule's effects
    # (`loop_effects`), the field of a proof's clause check (`fp_clause_effect`), the driver's
    # record of a `should_panic` proof, and the word `Panic` in Kani's codegen; so that a
    # shadowing binding, a write, a glob import or an alias fails here. A property's class is
    # named by its path only: no import of the variants of `PropertyClass` or of a renamed
    # `PropertyClass`, no type alias of it, no conversion into it from a string, and no string
    # "panic"; and the classes that the driver does not count as failures (a panic, a cover, a
    # coverage or a reachability check) are given in the reviewed number of places.
    def rs_files(rel):
        full = os.path.join(root, rel)
        if not os.path.isdir(full):
            return [rel]
        found = []
        for dirpath, _, files in os.walk(full):
            found += [os.path.relpath(os.path.join(dirpath, name), root) for name in files
                      if name.endswith('.rs')]
        return sorted(found)
    codes = {}
    def code_of(rel):
        if rel not in codes:
            codes[rel] = code(read(rel))
        return codes[rel]
    for name, places in (('panic_not_failure', ('kani-compiler/src',)),
                         ('panic_cut', ('kani-compiler/src',)),
                         ('loop_panic_cut', ('kani-compiler/src',)),
                         ('loop_effects', ('kani-compiler/src',)),
                         ('fp_clause_effect', ('kani-compiler/src',)),
                         ('should_panic', ('kani-driver/src/harness_runner.rs', 'kani-driver/src/call_cbmc.rs')),
                         ('Panic', ('kani-compiler/src/codegen_cprover_gotoc',))):
        found = [f'{rel}: {clause}' for place in places for rel in rs_files(place)
                 for clause in mentions(code_of(rel), name)]
        if hashlib.sha256('\n'.join(found).encode()).hexdigest() != DIGESTS[f'mentions {name}']:
            errors.append(f'the clauses that mention `{name}` are not the reviewed ones ({len(found)} '
                          'of them): a binding, a write or an alias of it changes what rules 17, 23 '
                          'and 24 read')
    class_uses = {cls: 0 for cls in NON_FAILURE_CLASS_USES}
    for rel in rs_files('kani-compiler/src'):
        c = code_of(rel)
        # An item starts the code or follows a `;`, `{` or `}`. Strings are not skipped: `code` cuts
        # a line at `//` also inside a string, so the quotes it leaves may not pair.
        item = r'(?:^|(?<=[;{}]))\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\s*\([^)]*\))?\s+)?'
        for statement in re.findall(item + r'(use\s[^;]*;)', c):
            if re.search(r'\bPropertyClass\b\s*(?:::|as\b)', statement):
                errors.append(f'{rel}: `{statement}` imports the variants of PropertyClass or renames it')
        if re.search(item + r'type\s+\w+[^;=]*=\s*[\w:]*\bPropertyClass\b', c):
            errors.append(f'{rel}: a type alias of PropertyClass')
        for clause in mentions(c, 'PropertyClass'):
            if re.search(r'(?:::|\.)\s*(?:from_str|try_from|parse|from_repr)\b|\btransmute\s*(?:::|\()',
                         clause):
                errors.append(f'{rel}: `{clause}` converts a value into a PropertyClass')
        if '"panic"' in c:
            errors.append(f'{rel}: the string "panic", the name of the class of a panic')
        for cls in class_uses:
            class_uses[cls] += len(re.findall(r'\bPropertyClass::' + cls + r'\b', c))
    if class_uses != NON_FAILURE_CLASS_USES:
        errors.append(f'codegen: the classes that are no failures are given in {class_uses} places, not '
                      f'{NON_FAILURE_CLASS_USES}: a check of one of these classes is no failure')
    if '#[derive(Debug, Clone, EnumString, AsRefStr, PartialEq)] #[strum(serialize_all = "snake_case")] ' \
            'pub enum PropertyClass {' not in code(as_text):
        errors.append('assert.rs: PropertyClass derives other conversions than the reviewed ones')
    # Whole texts the panic ways and the walks rely on: the codegen units' grouping by the ways
    # (`group_by_stubs`), the reach scan of a callee (`scan`), the walks' notion of a frame local
    # (`rvalue_is_local`, `ClauseFrame`), and the markers of the setters of a permitted panic,
    # which `checks_contract_permitting_panics` finds by them.
    for path, names in (('kani-compiler/src/kani_middle/codegen_units.rs', ('group_by_stubs',)),
                        ('kani-compiler/src/kani_middle/transform/check_aliasing.rs',
                         ('scan', 'rvalue_is_local'))):
        pfns = {}
        for name, fbody in functions(read(path)):
            pfns.setdefault(name, []).append(fbody)
        for name in names:
            body_code = one(pfns, name, errors, path)
            if body_code is not None and hashlib.sha256(body_code.encode()).hexdigest() != DIGESTS[name]:
                errors.append(f'{path}: {name} is not the reviewed text (its digest differs)')
    for start, key in (('struct ClauseFrame {', 'ClauseFrame'), ('impl ClauseFrame {', 'impl ClauseFrame')):
        i = ca_text.find(start)
        block = block_after(ca_text, i) if i >= 0 and ca_text.count(start) == 1 else None
        if block is None or hashlib.sha256(block.encode()).hexdigest() != DIGESTS[key]:
            errors.append(f'check_aliasing.rs: `{start}` is not the reviewed text (its digest differs)')
    lib = code(read('library/kani_core/src/lib.rs'))
    kf = code(read('kani-compiler/src/kani_middle/kani_functions.rs'))
    for marker, name, variant in (('SetPanicsOnlyIfModel', 'set_panics_only_if', 'SetPanicsOnlyIf'),
                                  ('SetPanicsIfModel', 'set_panics_if', 'SetPanicsIf')):
        if lib.count(f'#[kanitool::fn_marker = "{marker}"] #[unsafe(export_name = '
                     f'"__VERIFIER_kani_{name}")] pub fn {name}(cond: bool) -> PanicPermission {{') != 1 or \
                len(re.findall(r'\b' + marker + r'\b', lib)) != 1 or \
                kf.count(f'#[strum(serialize = "{marker}")] {variant},') != 1 or \
                len(re.findall(r'\b' + marker + r'\b', kf)) != 1:
            errors.append(f'lib.rs, kani_functions.rs: the setter {name} is not the model {marker}')

    # 28. At a byte of read-only memory the proof's most general caller holds no slot
    # (`watched_fp_enter`, whole, by digest: the assumption on the flag, right after the havoc).
    # The flag is the tracked object's (`watched_aliasing_initialize`, whole, and every clause
    # that mentions `TRACKED_READ_ONLY`), and the read-only set holds exactly the memory that rustc
    # interned as immutable, but thread-locals (the insertion's and the removal's text, every clause
    # that mentions `read_only_globals`, and `codegen_read_only_object_fn`, whole): an object in
    # the set that a program may write would drop every caller's state there.
    for path, names in (('library/kani_core/src/aliasing_footprint.rs', ('watched_fp_enter',)),
                        ('library/kani_core/src/aliasing_watched.rs', ('watched_aliasing_initialize',)),
                        ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs',
                         ('codegen_read_only_object_fn',))):
        pfns = {}
        for name, fbody in functions(read(path)):
            pfns.setdefault(name, []).append(fbody)
        for name in names:
            body_code = one(pfns, name, errors, path)
            if body_code is not None and hashlib.sha256(body_code.encode()).hexdigest() != DIGESTS[name]:
                errors.append(f'{path}: {name} is not the reviewed text (its digest differs)')
    for name, places in (('TRACKED_READ_ONLY', ('library/kani_core/src',)),
                         ('read_only_globals', ('kani-compiler/src',))):
        found = [f'{rel}: {clause}' for place in places for rel in rs_files(place)
                 for clause in mentions(code_of(rel), name)]
        if hashlib.sha256('\n'.join(found).encode()).hexdigest() != DIGESTS[f'mentions {name}']:
            errors.append(f'the clauses that mention `{name}` are not the reviewed ones ({len(found)} '
                          'of them): the read-only memory that the proof\'s caller holds no slot in '
                          'changes')
    for rel, text in (('kani-compiler/src/codegen_cprover_gotoc/codegen/operand.rs',
                       'if alloc.mutability == Mutability::Not { self.read_only_globals.insert(name.as_str().into()); }'),
                      ('kani-compiler/src/codegen_cprover_gotoc/codegen/static_var.rs',
                       'if self.tcx.is_thread_local_static(rustc_internal::internal(self.tcx, def.def_id())) { '
                       'let name: InternedString = symbol_name.as_str().into(); '
                       'self.read_only_globals.remove(&name); }')):
        if code_of(rel).count(text) != 1:
            errors.append(f'{rel}: the read-only set does not hold exactly the memory that rustc '
                          'interned as immutable, but thread-locals')

    # The proof's start assumes only its own two assumptions (the havoc's consistency and the
    # read-only one): no function or macro of the library that `watched_fp_enter` reaches assumes,
    # where an assumption could drop callers that the theorem covers (at some bytes of every global,
    # for one).
    lib_fns, lib_macros = {}, {}
    for f in ('aliasing.rs', 'aliasing_footprint.rs', 'aliasing_footprint_monitor.rs', 'aliasing_watched.rs',
              'aliasing_watched_monitor.rs', 'aliasing_watched_monitor_k.rs', 'aliasing_watched_monitor_m.rs',
              'lib.rs', 'mem.rs'):
        text = read(os.path.join('library/kani_core/src', f))
        for name, fbody in functions(text):
            lib_fns.setdefault(name, []).append((f, code(fbody)))
        for m in re.finditer(r'macro_rules!\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{', text):
            lib_macros.setdefault(m.group(1), []).append((f, block_after(text, m.end() - 1)))
    work, seen = [('fn', 'watched_fp_enter')], set()
    while work:
        kind, name = work.pop()
        if (kind, name) in seen or (kind, name) == ('fn', 'assume'):
            continue
        seen.add((kind, name))
        for f, c in (lib_fns if kind == 'fn' else lib_macros).get(name, []):
            found = len(re.findall(r'(?<![A-Za-z_])(?:super::|kani::)?assume\(', c))
            if found > (2 if (kind, name) == ('fn', 'watched_fp_enter') else 0):
                errors.append(f'{f}: {name}, which the proof\'s start reaches, assumes ({found} times): an '
                              'assumption there drops callers that the proof must cover')
            work += [('fn', callee) for callee in re.findall(r'\b([a-z_][a-z0-9_]*)\s*(?:::<[^>]*>)?\(', c)
                     if callee in lib_fns]
            work += [('macro', mac) for mac in re.findall(r'\b([a-z_][a-z0-9_]*)!\s*[\(\[\{]', c)
                     if mac in lib_macros]
    if ('fn', 'fp_same_wt') not in seen or ('fn', 'watched_fp_havoc') not in seen:
        errors.append('aliasing_footprint.rs: the walk from the proof\'s start misses the functions it calls')

    # 29. Every write and every deallocation of read-only memory fails as undefined behavior,
    # which rule 28 rests on: the monitors apply `read_only_write` after the borrow rules' result
    # (`aliasing_access_bytes`, `aliasing_dealloc`, `watched_aliasing_access_bytes`,
    # `watched_aliasing_dealloc` and `read_only_write`, whole), and the instrumentation asserts
    # `ACCESS_READ_ONLY` after every access that may write (`Access`, `AccessCount`,
    # `AccessBytes`) and after a deallocation (the whole `Dealloc` arm). A footprint stub's replay
    # applies no rule of read-only memory, since a footprint may declare a write that the function
    # never makes (`watched_fp_event` whole, and every clause that mentions `ACCESS_READ_ONLY` in
    # the instrumentation). And `is_read_only_object` answers from the read-only set alone: the
    # hook's lowering (`ReadOnlyObject`'s impl and `declare_read_only_object_fn`, whole), its
    # marker and registration, and every clause that mentions `is_read_only_object`.
    for path, names in (('library/kani_core/src/aliasing.rs',
                         ('aliasing_access_bytes', 'aliasing_dealloc', 'read_only_write')),
                        ('library/kani_core/src/aliasing_watched.rs',
                         ('watched_aliasing_access_bytes', 'watched_aliasing_dealloc')),
                        ('library/kani_core/src/aliasing_footprint.rs', ('watched_fp_event',)),
                        ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs',
                         ('declare_read_only_object_fn',)),
                        ('kani-compiler/src/kani_middle/transform/check_aliasing.rs',
                         ('insert_read_only_check',))):
        pfns = {}
        for name, fbody in functions(read(path)):
            pfns.setdefault(name, []).append(fbody)
        for name in names:
            body_code = one(pfns, name, errors, path)
            if body_code is not None and hashlib.sha256(body_code.encode()).hexdigest() != DIGESTS[name]:
                errors.append(f'{path}: {name} is not the reviewed text (its digest differs)')
    # Which intrinsic accesses are writes (`intrinsic_accesses`, whole): every atomic but loads and
    # fences, a copy's destination, `write_bytes`, the volatile, unaligned and nontemporal stores and
    # both places of `typed_swap_nonoverlapping`.
    ia = one(ca_fns, 'intrinsic_accesses', errors, 'check_aliasing.rs')
    if ia is not None and hashlib.sha256(ia.encode()).hexdigest() != DIGESTS['intrinsic_accesses']:
        errors.append('check_aliasing.rs: intrinsic_accesses is not the reviewed text (its digest differs): '
                      'check which of its accesses are writes')
    if ia is not None and ia.count('_ if name.starts_with("atomic_") && !name.contains("fence") => { '
                                   'let is_write = !name.starts_with("atomic_load"); '
                                   'self.access_count(body, &args[0], None, is_write, actions); }') != 1:
        errors.append('check_aliasing.rs: an atomic other than a load or a fence is not a write')
    hk_all = read('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs')
    i = hk_all.find('impl GotocHook for ReadOnlyObject {')
    ro_hook = block_after(hk_all, i) if i >= 0 and hk_all.count('impl GotocHook for ReadOnlyObject {') == 1 else None
    if ro_hook is None or hashlib.sha256(ro_hook.encode()).hexdigest() != DIGESTS['ReadOnlyObject hook']:
        errors.append('hooks.rs: the lowering of is_read_only_object is not the reviewed one')
    if code(hk_all).count('(KaniHook::ReadOnlyObject, Rc::new(ReadOnlyObject)),') != 1 or \
            code(read('kani-compiler/src/kani_middle/kani_functions.rs')).count(
                '#[strum(serialize = "ReadOnlyObjectHook")] ReadOnlyObject,') != 1:
        errors.append('hooks.rs, kani_functions.rs: is_read_only_object is not the ReadOnlyObject hook')
    found = [f'{rel}: {clause}' for rel in rs_files('library/kani_core/src')
             for clause in mentions(code_of(rel), 'is_read_only_object')]
    if hashlib.sha256('\n'.join(found).encode()).hexdigest() != DIGESTS['mentions is_read_only_object']:
        errors.append(f'the clauses that mention `is_read_only_object` are not the reviewed ones ({len(found)} '
                      'of them)')
    if ca.count('self.insert_access_checks(body, code, is_write, source, position); '
                'self.insert_read_only_check(body, code, is_write, source, position);') != 3 or \
            ca.count('insert_read_only_check(') != 4:
        errors.append('check_aliasing.rs: an access that may write does not assert that it wrote no '
                      'read-only memory')
    i = ca_text.find('Action::Dealloc { ptr, tag, size } => {')
    dealloc_arm = block_after(ca_text, ca_text.find('=> {', i) + 3) if i >= 0 else None
    if dealloc_arm is None or hashlib.sha256(dealloc_arm.encode()).hexdigest() != DIGESTS['dealloc_arm']:
        errors.append('check_aliasing.rs: the lowering of a deallocation is not the reviewed one: it must '
                      'assert that the memory is not read-only')
    found = [f'{CA}: {clause}' for clause in mentions(ca, 'ACCESS_READ_ONLY')]
    if hashlib.sha256('\n'.join(found).encode()).hexdigest() != DIGESTS['mentions ACCESS_READ_ONLY']:
        errors.append(f'check_aliasing.rs: the clauses that mention ACCESS_READ_ONLY are not the reviewed ones '
                      f'({len(found)} of them): a footprint stub\'s replay must apply no rule of read-only memory')

    # 30. The compiler's options and environment, for the ungated mode, which counts no footprint
    # proof from a run whose compiler ran other than as the driver started it. The compiler
    # records every Kani compiler option it parsed (all of `-C llvm-args`, whatever passed them)
    # and every variable of its environment that it read and that was set, through its one reader
    # of the environment; the driver compares them with the options it passed, from the helpers
    # that build them on each path, and with the variables it sets itself. rustc's own reads of its
    # environment (its logger's) are rustc's, as its options are.
    kc = code(read(os.path.join('kani-compiler', 'src', 'kani_compiler.rs')))
    if not in_order(kc, ['args.extend(config.opts.cg.llvm_args.iter().cloned()); let mut args = '
                         'Arguments::parse_from(args); args.kani_compiler_args = '
                         'config.opts.cg.llvm_args.clone();']) or \
            mentions(kc, 'kani_compiler_args') != ['args.kani_compiler_args = '
                                                   'config.opts.cg.llvm_args.clone();']:
        errors.append('kani_compiler.rs: the compiler does not record every Kani compiler option it '
                      'parsed')
    if mentions(code(read(os.path.join('kani-compiler', 'src', 'args.rs'))), 'kani_compiler_args') != \
            ['#[arg(skip)] pub kani_compiler_args: Vec<String>,']:
        errors.append('args.rs: the record of the Kani compiler options is a command line option')
    ci = code(read(os.path.join('kani-compiler', 'src', 'codegen_cprover_gotoc',
                                'compiler_interface.rs')))
    cu = code(read(os.path.join('kani-compiler', 'src', 'kani_middle', 'codegen_units.rs')))
    if mentions(ci, 'kani_compiler_args') != ['queries.args().kani_compiler_args.clone(),',
                                              'kani_compiler_args: Vec<String>,',
                                              'kani_compiler_args,'] or \
            mentions(cu, 'kani_compiler_args') != 2 * ['kani_compiler_args: '
                                                       'queries.args().kani_compiler_args.clone(),'] or \
            mentions(ci, 'kani_compiler_env') != ['kani_compiler_env: '
                                                  'crate::environment::take_record(),'] or \
            mentions(cu, 'kani_compiler_env') != ['kani_compiler_env: '
                                                  'crate::environment::take_record(),']:
        errors.append('compiler_interface.rs, codegen_units.rs: the metadata does not hold the '
                      'compiler\'s record of its options and environment')
    env_rel = os.path.join('kani-compiler', 'src', 'environment.rs')
    en = code(read(env_rel))
    if 'static RECORD: Mutex<(BTreeMap<String, String>, bool)> = Mutex::new((BTreeMap::new(), '\
            'false));' not in en or en.count('RECORD') != 3:
        errors.append('environment.rs: the record of the compiler\'s environment is not its one '
                      'static')
    en_fns = {}
    for name, body in functions(read(env_rel)):
        en_fns.setdefault(name, []).append(body)
    if one(en_fns, 'var', errors, 'environment.rs') != (
            '{ let value = std::env::var_os(name); if let Some(value) = &value { let value = '
            'value.to_string_lossy().into_owned(); let mut record = RECORD.lock().unwrap(); if '
            'record.1 && record.0.get(name) != Some(&value) { drop(record); panic!( "the compiler '
            'read the environment variable `{name}` after it wrote the record of \\ its environment '
            'in the metadata" ); } record.0.insert(name.to_string(), value); } match value { '
            'Some(value) => value.into_string().map_err(VarError::NotUnicode), None => '
            'Err(VarError::NotPresent), } }') or \
            one(en_fns, 'take_record', errors, 'environment.rs') != (
                '{ let mut record = RECORD.lock().unwrap(); record.1 = true; record.0.clone() }'):
        errors.append('environment.rs: the compiler\'s reader of its environment does not record '
                      'every variable it reads that is set, or lets a read escape the record')
    # No other reader of the environment at run time: no `env::var`, `var_os`, `vars` or `vars_os`
    # (by any path or import), no logger filter that reads it, no `getenv` or `environ`.
    readers = re.compile(r'\benv\s*::\s*(?:var|var_os|vars|vars_os)\b|\buse\s+std\s*::\s*env\s*'
                         r'(?:as\b|::\s*(?:\{[^}]*\b(?:var|var_os|vars|vars_os|\*)[^}]*\}|'
                         r'(?:var|var_os|vars|vars_os|\*)))|\b(?:try_)?from_(?:default_)?env'
                         r'(?:_lossy)?\b|\bgetenv\b|\benviron\b')
    found = [f'{rel}: {m.group(0)}' for place in ('kani-compiler/src', 'kani_metadata/src',
                                                  'cprover_bindings/src')
             for rel in rs_files(place) for m in readers.finditer(code_of(rel))]
    if found != [f'{env_rel}: env::var_os']:
        errors.append('the compiler reads its environment outside its one reader '
                      f'(environment.rs): {found}')
    ci_ta = sum(code_of(rel).count('take_record(') for rel in rs_files('kani-compiler/src'))
    if ci_ta != 3:
        errors.append('the compiler takes the record of its environment other than for its metadata')
    # The driver's side: the options it passed, from the helpers that build the options of each
    # path, and the variables it sets.
    def driver_fn(rel, name):
        fns = {}
        for n, body in functions(read(rel)):
            fns.setdefault(n, []).append(body)
        return one(fns, name, errors, rel)
    if driver_fn(os.path.join('kani-driver', 'src', 'util.rs'), 'kani_arg_tokens') != (
            '{ kani_args .into_iter() .flat_map(|arg| '
            'arg.as_inner().split_whitespace().map(String::from).collect::<Vec<_>>()) .collect() }'):
        errors.append('util.rs: kani_arg_tokens does not split the options as rustc does')
    sf = os.path.join('kani-driver', 'src', 'call_single_file.rs')
    cg = os.path.join('kani-driver', 'src', 'call_cargo.rs')
    if driver_fn(sf, 'single_file_kani_args') != (
            '{ let mut kani_args = self.kani_compiler_local_flags(); '
            'kani_args.extend(self.kani_compiler_setting_checks()); '
            'kani_args.push(format!("--reachability={}", self.reachability_mode()).into()); '
            'kani_args }') or \
            driver_fn(cg, 'std_kani_args') != (
                '{ let mut kani_args = self.kani_compiler_local_flags(); '
                'kani_args.push(KaniArg::from("--ignore-global-asm")); '
                'kani_args.extend(self.kani_compiler_setting_checks()); '
                'kani_args.push(self.reachability_arg()); kani_args }') or \
            driver_fn(cg, 'cargo_local_kani_args') != (
                '{ let mut kani_args = self.kani_compiler_dependency_flags(); '
                'kani_args.push(self.reachability_arg()); '
                'kani_args.extend(self.kani_compiler_local_flags()); kani_args }'):
        errors.append('call_single_file.rs, call_cargo.rs: the options the driver compares are not '
                      'those it passes')
    if mentions(code(read(sf)), 'encode_as_rustc_arg') != [
            'encode_as_rustc_arg}', 'cmd.pass_rustc_arg(encode_as_rustc_arg(&kani_args),'] or \
            'let kani_args = self.single_file_kani_args();' not in code(read(sf)) or \
            mentions(code(read(cg)), 'encode_as_rustc_arg') != [
                'encode_as_rustc_arg}', 'rustc_args.push(encode_as_rustc_arg(&self.std_kani_args()));',
                'rustc_args.push(encode_as_rustc_arg(&self.kani_compiler_dependency_flags()));',
                'PassTo::OnlyLocalCrate) .pass_rustc_arg(encode_as_rustc_arg(&kani_pkg_args),'] or \
            'let mut kani_pkg_args = vec![self.reachability_arg()]; '\
            'kani_pkg_args.extend(self.kani_compiler_local_flags());' not in code(read(cg)):
        errors.append('call_single_file.rs, call_cargo.rs: the driver passes Kani compiler options '
                      'other than those it compares')
    pj = code(read(os.path.join('kani-driver', 'src', 'project.rs')))
    if mentions(pj, 'passed') != [
            'let passed = kani_arg_tokens(&session.cargo_local_kani_args());', 'passed) }',
            'let passed = kani_arg_tokens(&self.session.single_file_kani_args());', 'passed,',
            'let passed = kani_arg_tokens(&session.std_kani_args());', 'passed) }'] or \
            mentions(pj, 'passed_kani_compiler_args') != [
                'pub passed_kani_compiler_args: Vec<String>,', 'passed_kani_compiler_args: Vec<String>,',
                'passed_kani_compiler_args,']:
        errors.append('project.rs: the options the driver compares are not those of its build')
    # The variables the driver accepts: those that only change what the compiler logs or prints,
    # each with the reason on the line above it.
    runner_text = read(RUNNER)
    if mentions(code(runner_text), 'COMPILER_ENV_WITHOUT_CODEGEN') != [
            'const COMPILER_ENV_WITHOUT_CODEGEN: [&str;',
            'env.keys().find(|name| !COMPILER_ENV_WITHOUT_CODEGEN.contains(&name.as_str())).map(|name| {'] or \
            'const COMPILER_ENV_WITHOUT_CODEGEN: [&str; 4] = [ "KANI_LOG", "CACHE_STATS", '\
            '"KANI_REACH_DEBUG", "GLIBC_TUNABLES", ];' not in code(runner_text) or \
            len(re.findall(r'\n    // [^\n]+\n    "(?:KANI_LOG|CACHE_STATS|KANI_REACH_DEBUG|GLIBC_TUNABLES)",',
                           runner_text)) != 4:
        errors.append('harness_runner.rs: the driver accepts environment variables of the compiler '
                      'other than KANI_LOG, CACHE_STATS, KANI_REACH_DEBUG and GLIBC_TUNABLES, or one '
                      'without its reason')
    # Every crate's compiler fails closed on the rustc settings that drop a check: the MIR passes
    # with aliasing checks, rustc's UB checks in the ungated mode; the driver asks it of every
    # crate it compiles (the dependency flags, the single file, the std build).
    if not in_order(kc, ['args.kani_compiler_args = config.opts.cg.llvm_args.clone(); '
                         'init_session(&args, matches!(config.opts.error_format, '
                         'ErrorOutputType::Json { .. })); if let Some(msg) = '
                         'check_rustc_settings(&args, &config.opts) { '
                         'EarlyDiagCtxt::new(config.opts.error_format).early_fatal(msg); }']) or \
            mentions(kc, 'check_rustc_settings') != [
                'fn check_rustc_settings(args: &Arguments,',
                'if let Some(msg) = check_rustc_settings(&args,'] or \
            'const KANI_MIR_PASSES: [(&str, bool); 2] = [("RemoveStorageMarkers", false), '\
            '("SingleUseConsts", false)];' not in kc or \
            mentions(kc, 'KANI_MIR_PASSES') != [
                'const KANI_MIR_PASSES: [(&str,',
                'enabled)| !KANI_MIR_PASSES.contains(&(pass.as_str(),']:
        errors.append('kani_compiler.rs: a compilation does not fail on the rustc settings that drop '
                      'a check')
    kc_fns = {}
    for name, body in functions(read(os.path.join('kani-compiler', 'src', 'kani_compiler.rs'))):
        kc_fns.setdefault(name, []).append(body)
    # A crate that writes its own MIR fails with `--keep-ub-checks`, which the compiler keeps from
    # its options for that check.
    if one(kc_fns, 'after_expansion', errors, 'kani_compiler.rs') != (
            '{ if self.keep_ub_checks && tcx.features().custom_mir() { tcx.dcx().fatal( '
            '"`#![feature(custom_mir)]` writes MIR on which rustc runs none of its passes, so it \\ '
            'gets none of rustc\'s UB checks, which the proofs of footprint contracts rely on in \\ '
            'the ungated mode: remove the MIR written with it from this crate", ); } '
            'Compilation::Continue }') or \
            not in_order(kc, ['if let Some(msg) = check_rustc_settings(&args, &config.opts) { '
                              'EarlyDiagCtxt::new(config.opts.error_format).early_fatal(msg); } '
                              'self.keep_ub_checks = args.keep_ub_checks;']) or \
            [m for m in mentions(kc, 'keep_ub_checks') if 'self.keep_ub_checks' in m] != [
                'self.keep_ub_checks = args.keep_ub_checks;',
                'self.keep_ub_checks = args.keep_ub_checks;',
                'if self.keep_ub_checks && tcx.features().custom_mir() {']:
        errors.append('kani_compiler.rs: a crate that writes its own MIR does not fail in the ungated '
                      'mode')
    # Every function that Kani codegens and that contains custom MIR, written or inlined, fails in the
    # ungated mode, whatever crate it comes from: the bodies, not the features, which a macro's
    # allowance gets past.
    km = code(read(os.path.join('kani-compiler', 'src', 'kani_middle', 'mod.rs')))
    km_fns = {}
    for name, body in functions(read(os.path.join('kani-compiler', 'src', 'kani_middle', 'mod.rs'))):
        km_fns.setdefault(name, []).append(body)
    if not in_order(km, ['transform::check_aliasing::check_footprint_stub_starts(tcx, queries, items); '
                         'if queries.args().keep_ub_checks { reject_custom_mir(tcx, items); } '
                         'tcx.dcx().abort_if_errors(); }']) or \
            mentions(km, 'reject_custom_mir') != ['reject_custom_mir(tcx,',
                                                  'fn reject_custom_mir(tcx: TyCtxt,'] or \
            hashlib.sha256(str(one(km_fns, 'reject_custom_mir', errors,
                                   'kani_middle/mod.rs')).encode()).hexdigest() != \
                DIGESTS['reject_custom_mir']:
        errors.append('kani_middle/mod.rs: a reached function that contains custom MIR, written or '
                      'inlined, does not fail in the ungated mode')
    crs = one(kc_fns, 'check_rustc_settings', errors, 'kani_compiler.rs')
    if crs is not None and hashlib.sha256(crs.encode()).hexdigest() != DIGESTS['check_rustc_settings']:
        errors.append('kani_compiler.rs: check_rustc_settings is not the reviewed check of the MIR '
                      'passes and of rustc\'s UB checks')
    ka_code = code(read(os.path.join('kani-compiler', 'src', 'args.rs')))
    if mentions(ka_code, 'keep_mir_passes') != ['#[clap(long)] pub keep_mir_passes: bool,'] or \
            mentions(ka_code, 'keep_ub_checks') != ['#[clap(long)] pub keep_ub_checks: bool,']:
        errors.append('args.rs: the options that check the rustc settings are not plain flags')
    if driver_fn(sf, 'kani_compiler_setting_checks') != (
            '{ let features = &self.args.common_args.unstable_features; let mut flags: Vec<KaniArg> '
            '= vec![]; if features.contains(UnstableFeature::AliasingChecks) { '
            'flags.push("--keep-mir-passes".into()); } if '
            'features.contains(UnstableFeature::AliasingFootprintsUngated) && '
            '!self.args.prove_safety_only { flags.push("--keep-ub-checks".into()); } flags }') or \
            driver_fn(sf, 'kani_compiler_dependency_flags') != (
                '{ let mut flags = vec![check_version()]; if self.args.ignore_global_asm { '
                'flags.push("--ignore-global-asm".into()); } '
                'flags.extend(self.kani_compiler_setting_checks()); flags }') or \
            mentions(code(read(sf)), 'kani_compiler_setting_checks') != [
                'kani_args.extend(self.kani_compiler_setting_checks());',
                'pub fn kani_compiler_setting_checks(&self) -> Vec<KaniArg> {',
                'flags.extend(self.kani_compiler_setting_checks());'] or \
            mentions(code(read(cg)), 'kani_compiler_setting_checks') != [
                'kani_args.extend(self.kani_compiler_setting_checks());']:
        errors.append('call_single_file.rs, call_cargo.rs: the driver does not ask every crate\'s '
                      'compiler to check its rustc settings')
    if w is None or not w.endswith(
            'project.metadata.iter().find_map(|md| { kani_compiler_args_difference( '
            '&md.kani_compiler_args, &project.passed_kani_compiler_args, ) .or_else(|| '
            'kani_compiler_env_difference(&md.kani_compiler_env)) }) }'):
        errors.append('harness_runner.rs: footprint_run_weakened does not compare the compiler\'s '
                      'options and environment with the driver\'s')
    run_fns = {}
    for name, body in functions(read(RUNNER)):
        run_fns.setdefault(name, []).append(body)
    allow = one(run_fns, 'cbmc_arg_outside_allowlist', errors, 'harness_runner.rs')
    if allow is not None and \
            hashlib.sha256(allow.encode()).hexdigest() != DIGESTS['cbmc_arg_outside_allowlist']:
        errors.append('harness_runner.rs: cbmc_arg_outside_allowlist is not the reviewed allowlist')
    if one(run_fns, 'kani_compiler_args_difference', errors, 'harness_runner.rs') != (
            '{ let mut unmatched: std::collections::HashMap<&str, usize> = '
            'std::collections::HashMap::new(); for arg in passed { '
            '*unmatched.entry(arg.as_str()).or_default() += 1; } for arg in ran { match '
            'unmatched.get_mut(arg.as_str()) { Some(count) if *count > 0 => *count -= 1, _ => { '
            'return Some(format!( "the compiler that built the harness\'s crate ran with the Kani '
            'compiler \\ option `{arg}`, which Kani did not pass itself {CACHED_BUILD_NOTE}" )); } } '
            '} passed.iter().find(|arg| unmatched.get(arg.as_str()).is_some_and(|count| *count > '
            '0)).map( |arg| { format!( "the compiler that built the harness\'s crate ran without the '
            'Kani compiler \\ option `{arg}`, which Kani passes {CACHED_BUILD_NOTE}" ) }, ) }') or \
            one(run_fns, 'kani_compiler_env_difference', errors, 'harness_runner.rs') != (
                '{ env.keys().find(|name| !COMPILER_ENV_WITHOUT_CODEGEN.contains(&name.as_str()))'
                '.map(|name| { format!( "the compiler that built the harness\'s crate read the '
                'environment variable `{name}`, \\ which can change the code it builds '
                '{CACHED_BUILD_NOTE}" ) }) }'):
        errors.append('harness_runner.rs: the comparison of the compiler\'s options or environment '
                      'is not the reviewed one: options as multisets, variables only those that '
                      'cannot change the code')

    for e in errors:
        print(e)
    if not errors:
        print('the placement, extent, gate, separate-case, store, walk, clause, harness-start, '
              'loop-head, initial-data, record, havoc, input, loop-clause, range, value, argument, '
              'result, exact-set, panic, proof-clause, compiler-option and compiler-environment '
              'sites hold')
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else '.'))
