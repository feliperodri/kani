# Extended Miri corpus for `-Z aliasing-checks`

All Kani results below come from one build: kani-alias at commit 9c7a473f8 (built 2026-11-05
02:57 UTC, no sources newer than the build), with the patched CBMC in
`contracts-ghost/tools`. Miri: nightly-2026-10-21, Miri checkout 8922469
(`untrusted/miri-src/miri`), always with `-Zmiri-tree-borrows`.

## Result

No test in the corpus has Kani passing where Miri reports a Tree Borrows violation, and no test
has Kani reporting an aliasing violation where Miri passes. The 32 MISSED rows are all UB
classes that Kani does not check with or without `-Z aliasing-checks` (reference validity,
uninitialized memory, overlapping MIR assignments, provenance-free pointers, place projections,
address-dependent alignment). Every one of them also passes with the flag off. One of the four
FALSE ALARM rows (`ptr_raw.rs`) is caused by the aliasing instrumentation: Kani reports it with
the flag on and passes with the flag off.

## Setup

- `ext/inventory.py` classifies each of the 1105 `.rs` files in `tests/{pass,pass-dep,fail,fail-dep}`
  and writes `inventory.csv` (path, in_scope, reason). 363 are in scope: the 164 first-corpus
  files still in scope plus 199 new ones. `pass/tree_borrows/cell-inside-struct.rs` moved out
  of scope. It needs `-Zmiri-tree-borrows-no-precise-interior-mut`, and Kani has no imprecise
  interior-mutability mode.
- `port.py` (extended: `port.py <tests> <out> [inventory.csv]`) ports them to `ported-ext/`.
  For each test it picks the `tree` revision if there is one, takes that revision's
  compile-flags and `//@edition` (default 2021, as Miri's harness uses), and drops only the
  borrow-tracker selection flags (`-Zmiri-tree-borrows`, `-implicit-writes`,
  `-Zmiri-disable-stacked-borrows`). Kani gets the edition and the rustc (non `-Zmiri`) flags
  through RUSTFLAGS, except `-Cdebug-assertions=no` (see "Flag effects").
- `ext/run_all_ext.sh` / `ext/run_one_ext.sh` run Kani with `-Z aliasing-checks --default-unwind 10`,
  `prlimit --as` 6 GiB, `timeout 900`, 2 jobs, peak RSS from `/usr/bin/time`, and Miri TB (plus
  SB for reference). They append CSV rows under flock and skip rows already present.
  `ext/classify_kani.py` turns a Kani log into a verdict. `ext/summarize.py` builds the tables.
- `run_one.sh` (first corpus runner) is fixed: it now strips only the exact
  `-Zmiri-tree-borrows` / `-Zmiri-tree-borrows-implicit-writes` flags, so
  `-Zmiri-tree-borrows-no-precise-interior-mut` reaches Miri.

Kani verdicts: UB = an `(aliasing checks)` property failed; UB_OTHER = another memory-safety
check failed (dereference, bounds, alignment, offset); INCONCLUSIVE = only "Kani's aliasing checks
do not know / cannot check" failed; UNWIND, UNSUPPORTED, FAIL_ASSERT (only program assertions
failed), OOM, KANI_CRASH, CBMC_CRASH, TIMEOUT. In the tables, Kani UB means UB or UB_OTHER.

## Confusion table (Kani vs Miri Tree Borrows)

| class | old (164) | new (199) | total |
|---|---:|---:|---:|
| both UB | 77 | 56 | 133 |
| both pass | 57 | 33 | 90 |
| MISSED (Kani pass, Miri UB) | 0 | 32 | 32 |
| FALSE ALARM, aliasing check (Kani UB, Miri pass) | 0 | 0 | 0 |
| FALSE ALARM, other check (Kani UB_OTHER, Miri pass) | 0 | 4 | 4 |
| inconclusive | 18 | 26 | 44 |
| error: Kani OOM (6 GiB) | 10 | 14 | 24 |
| error: Kani compiler crash | 0 | 15 | 15 |
| error: unwinding bound (10) | 1 | 10 | 11 |
| error: CBMC crash (shadow memory invariant) | 1 | 4 | 5 |
| error: unsupported construct | 0 | 3 | 3 |
| error: spurious assertion failure | 0 | 1 | 1 |
| error: Miri error | 0 | 1 | 1 |
| total | 164 | 199 | 363 |

Kani verdict by Miri TB verdict:

| Kani \ Miri TB | UB | pass | error |
|---|---:|---:|---:|
| UB (aliasing) | 90 | 0 | 0 |
| UB_OTHER | 43 | 4 | 0 |
| pass | 32 | 90 | 1 |
| INCONCLUSIVE | 23 | 21 | 0 |
| OOM | 4 | 20 | 0 |
| KANI_CRASH | 9 | 6 | 0 |
| UNWIND | 6 | 5 | 0 |
| CBMC_CRASH | 0 | 5 | 0 |
| UNSUPPORTED | 0 | 3 | 0 |
| FAIL_ASSERT | 0 | 1 | 0 |

Inconclusive messages: 33 "do not know which reference this pointer was derived from", 8
"result depends on the order in which Tree Borrows visits the exposed pointers", 4 foreign
functions (`miri_get_alloc_id` twice, `write`, `malloc`). No timeouts. Kani wall time median 6 s,
p90 96 s, max 661 s, 17336 s in total. Peak RSS median 192 MB; 24 runs hit the 6 GiB cap.

## MISSED (Kani pass, Miri TB UB), all 32 also pass without `-Z aliasing-checks`

None of these is a Tree Borrows error in Miri. They fall into seven gaps in Kani's base checks:

1. Reference validity at creation (17). The program builds a dangling, null, unaligned or
   oversized reference or Box without reading through it, and Miri's validity check rejects
   the value. Kani only checks accesses. Reduced example: `let r: &i32 = unsafe { &*ptr::null() };`
   (`validity/cast_null_ref.rs`). Files: `validity/{cast_dangling_ref, cast_null_ref,
   cast_unaligned_ref, dangling_ref1, dangling_ref2, dangling_ref3, deref_dangling_ref,
   deref_null_box, deref_null_ref, deref_unaligned_box, deref_unaligned_ref, maybe_dangling_null,
   maybe_dangling_ref_too_big, too-big-slice, too-big-unsized}.rs`,
   `dangling_pointers/deref_dangling_ref.rs`, `unaligned_pointers/maybe_dangling_unalighed.rs`,
   `branchless-select-i128-pointer.rs` (transmute of integers to `&str` that lost provenance).
   Related to aliasing: Miri's retag of such a reference is where Tree Borrows would also
   object. Kani's `new_borrow` does not check that the pointee is dereferenceable.
2. Enum validity through a pointer (1): `validity/transmute_through_ptr.rs` writes 44 into a
   `bool`-like enum through `*mut u8`, then reads it as the enum.
3. Uninitialized memory (3): `intrinsics/ptr_metadata_uninit_{slice_data,slice_len,thin}.rs`
   read uninitialized pointer metadata. Kani's uninit checks are off by default.
4. Overlapping MIR assignment (2): `overlapping_assignment.rs` and
   `overlapping_assignment_aggregate.rs` use custom MIR `*ptr1 = *ptr2` with `ptr1 == ptr2`.
   Kani does not check that assignments do not overlap.
5. Pointers without provenance (2): `provenance/provenance_transmute.rs` reads through an
   integer transmuted to a pointer (no provenance, so UB in Miri). Kani treats the transmute like an
   exposing cast. `provenance/ptr_invalid_offset.rs`: `ptr::without_provenance(addr).offset(1)`
   is UB, but Kani does not check offsets of pointers without provenance.
6. Place projections on dangling or out-of-bounds pointers (4): `let _ = (*p).1;` with `p`
   freed or one-past-the-end is in-bounds pointer arithmetic UB even without an access.
   Files: `dangling_pointers/dangling_pointer_project_underscore_{let,let_type_annotation,match}.rs`,
   `dangling_pointers/out_of_bounds_project.rs`.
7. Alignment that depends on where an allocation is placed (2). `unaligned_pointers/atomic_unaligned.rs`
   reads a `[u32; 2]` as `u64`. CBMC never places that array at an address that is 4 mod 8, so
   the alignment check cannot fail. A reduced harness has `kani::cover!(p as usize % 8 == 4)`
   UNSATISFIABLE and the misaligned-dereference check SUCCESS. This is a soundness gap in Kani's
   alignment check. `unaligned_pointers/intptrcast_alignment_check.rs` aligns the address by hand.
   It is UB only under Miri's `-Zmiri-symbolic-alignment-check`, so Kani passing it is
   expected.

## FALSE ALARM (Kani reports UB, Miri TB passes)

None of these is an aliasing-check report (0 rows with Kani UB and Miri pass).

- `pass/ptr_raw.rs`, caused by `-Z aliasing-checks`. It passes with the flag off.
  Reduced: `unsafe { let _ = addr_of!(*ptr::without_provenance::<i32>(0)); }` fails with
  "dereference failure: pointer invalid", and with address 1 it fails with "misaligned pointer
  to reference cast". The instrumentation treats `&raw const *p` like a reference creation and
  checks it. Miri does not retag raw borrows, and the expression does not access memory.
  `let _ = *p;` is not flagged.
- `pass/ptr_int_from_exposed.rs`, base Kani. It also fails with the flag off.
  `ptr::with_exposed_provenance(y_addr).with_addr(x_addr)` is a wildcard-provenance pointer in Miri,
  so `*ptr` may read `x`. Kani keeps `y`'s object and reports "pointer outside object bounds".
- `pass/zero-sized-accesses-and-offsets.rs`, base Kani. It also fails with the flag off.
  `offset_from` of dangling ZST pointers ("should point to the same allocation"), `write_bytes`
  of zero `()` values on a dangling pointer ("memset destination region writeable"), and zero-size
  reads through null or dangling pointers are all allowed in Rust.
- `pass/disable-alignment-check.rs`, flag-dependent. Miri runs with `-Zmiri-disable-alignment-check`
  and Kani has no such mode. This one is expected.

## Other findings

- Spurious assertion failures in base Kani (also with the flag off): `pass/packed-struct-dyn-trait.rs`
  (`sized == un_sized`, `size_of_val` through a packed `dyn` field) and `pass/dst-field-align.rs`
  (`f.b.get() == 11`, reported together with an inconclusive check).
- Kani compiler crashes (15, all also crash with the flag off where checked):
  `rustc_mir_transform/src/validate.rs:261` on the custom-MIR tests (`function_calls/arg_inplace_*`,
  `return_pointer_aliasing_*`, `return_place_on_heap`, `drop_type_without_drop_glue`); the
  `rmeta/decoder.rs:1494` "AnonConst did not have any attributes" panic on code that reaches
  `RandomState::new` (`address-reuse`, `hashmap`); `async-drop` (async closures to SMIR);
  `tail_calls/dangling-local-var` (`become`); `unsized` (`expr.rs:892`, unsized field projection).
  Because of these, 9 Miri-UB tests (8 protector / return-place tests) are not checked at all.
- CBMC crashes (5): shadow-memory invariant "value set contains integer_address" in
  `aliasing_forget_tags` / `aliasing_load_tag` (`basic_aliasing_model`, `async-niche-aliasing`,
  `intptrcast`, `packed_struct`, `vecdeque`). These are specific to the aliasing instrumentation
  with the patched CBMC.
- Kani reports aliasing UB where Miri reports a different UB in 10 tests (both UB): writes to
  read-only statics or promoted constants (`static_memory_modification{1,2,3}`, `modifying_constants`),
  integer-to-pointer accesses without an exposed pointer (`wild_pointer_deref`, `deref-invalid-ptr`,
  `ptr_int_unexposed`), use after free (`dangling_pointer_deref`), `stack_free`, and `ptr_swap_nonoverlapping`.

## Changes across builds and flags

- Rows that started before the second rebuild (13 on the first build, 172 on the second) were
  rerun on 9c7a473f8. None of the 185 has a different Kani or Miri verdict (`ext/builds.csv`,
  earlier logs in `ext/logs-AB/`, earlier rows in `ext/results-raw-ABC.csv`).
- Flag effects: Kani was first given `-Cdebug-assertions=no` from the alignment tests'
  compile-flags. That flag turns off rustc's alignment check for raw-pointer dereferences,
  which is the check Kani relies on, so `unaligned_ptr2.rs` passed. With the flag removed for
  Kani, `unaligned_ptr2` went pass -> UB_OTHER and `unaligned_ptr4` went UNWIND -> UB_OTHER. The
  other 11 rows did not change (`ext/results-debugassert-kani.csv`). This is a pitfall in Kani
  itself: building with debug assertions off silently drops the alignment check.
- Compared with the first corpus run (`results-0e902a603-patched.csv`, 12 GiB limit, Kani on
  edition 2015): `error-range` and `transmute-unsafecell` now compile (edition 2021) and agree.
  Eight rows that previously failed after about 550 s at 12 GiB, plus `interior_mutability`
  (was TIMEOUT) and `tree-borrows.rs` (was pass), are now OOM at 6 GiB. `basic_aliasing_model`
  is now a CBMC crash. `unknown-bottom-gc` went inconclusive -> UNWIND. `cell-inside-struct`
  (pass) now gets the imprecise flag in Miri, which passes, so it is excluded.
- Not modelled: Tree Borrows implicit writes (the `-Zmiri-tree-borrows-implicit-writes` revisions
  run without it, as in the first corpus).

## Excluded tests (742 of 1105)

| reason | count |
|---|---:|
| not about aliasing | 283 |
| threads/concurrency | 153 |
| FFI/foreign calls Kani doesn't model | 146 |
| unsupported by Kani (SIMD / target-specific intrinsics) | 48 |
| I/O/filesystem/env | 41 |
| panics/unwinding semantics | 27 |
| Miri-specific helper or extern (check_nondet, miri_* functions, #[miri_start]) | 11 |
| unsupported by Kani (custom allocator / allocator layout contract) | 10 |
| compile-time error test | 9 |
| unsupported by Kani (C variadics) | 5 |
| unsupported by Kani (async runtime: tokio) | 5 |
| unsupported by Kani (#![no_core]) | 1 |
| unsupported by Kani (field offsets of extern types) | 1 |
| needs external crates (pass-dep build) | 1 |
| Kani has no imprecise interior-mutability mode | 1 |
| Stacked-Borrows-only (no Tree Borrows variant / revision) | 0 |

"Not about aliasing" by sub-reason: value validity 48, float semantics 31, arithmetic 26,
safe code only 24, fn pointer ABI/validity 20, uninitialized memory 13, pattern-matching
validity 10, vtable/never/enum validity 10, safe async code 5, other single topics 96 (plain
"not about aliasing", leaks, liveness, ABI, layout, and so on). See `inventory.csv` for each file.
No test was excluded as Stacked-Borrows-only. The first corpus's `stacked_borrows/` tests stay
in scope, and Miri TB is the reference for them.

## Files

- `inventory.csv` (also `ext/inventory.csv`), `results-extended.csv`, this file.
- Scripts: `port.py`, `run_one.sh` (fixed), `ext/{inventory,classify_kani,summarize}.py`,
  `ext/run_{all,one}_ext.sh`, `ext/off_one.sh` (flag-off rechecks, logs in `ext/logs-off/`).
- Raw data: `ext/results-raw.csv`, logs in `ext/logs/`, `ext/REBUILD.txt` (build timeline).
