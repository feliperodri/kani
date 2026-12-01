# Status against PLAN.md

Branch `aliasing-core`, worktree `/local/home/felisous/kani-alias`, local only (not pushed).
Last updated 2026-10-23 at commit `77c5158e6`.

Honest summary: the implementation (evidence A) runs ahead of the plan, and evidence B (Verus) and
the LaTeX report do not exist. Miri evidence (C) is a home-made litmus suite, not Miri's own tests.
The plan's per-stage gates were not followed; work so far has to be re-validated stage by stage.

## Gate status per stage

Legend: done / partial / missing.

| Plan stage | Kani impl (A) | Verus (B) | Miri differential (C) | Regressions | Perf measured | Commit |
|---|---|---|---|---|---|---|
| 0 Tags + instrumentation | done | missing | litmus only | `tests/expected/aliasing` | partial (6 harnesses) | 816ce0a1c |
| 1 Ancestry | done (bitmask per tag) | missing | litmus only | yes | partial | 816ce0a1c |
| 2 Valid/Invalid | done | missing | litmus only | yes | partial | 816ce0a1c |
| 3 Shared vs mutable | done | missing | litmus only | yes | partial | 816ce0a1c |
| 4 Local vs foreign | done | missing | litmus only | yes | partial | 816ce0a1c |
| 5 Byte/range | done via one nondeterministic tracked byte + lazy "initialized" bit | missing | litmus only | yes | partial | 816ce0a1c, 4b12d2b3d |
| 6 TB permission machine | partial: reserved/active/frozen/disabled/conflicted; not checked against a pinned TB version | missing | litmus only | yes | partial | 816ce0a1c..4b12d2b3d |
| 7 Reserved/activation | done (falls out of 6) | missing | litmus only (two-phase test inconclusive) | yes | partial | 816ce0a1c |
| 8 Freezing + UnsafeCell | done for struct/tuple/closure/array layouts within 64 bytes | missing | litmus only | yes | partial | d76961986 |
| 9 Protectors | done (strong only; no protector-end access; no weak protectors for Box) | missing | litmus only | yes | partial | 4b12d2b3d |
| 10 Deallocation | partial: dealloc under protector only; dealloc-as-write missing | missing | litmus only | yes | partial | 60cf07300 |
| 11 Provenance/exposure | partial: exposed provenance (TB wildcard) done; pointers stored in memory missing (unknown tag) | missing | litmus only | yes | partial | 92a051749, ad5eb12a9, 9842dde20 |
| 12 Advanced | partial: ZST, packed, enum, Pin tests; uninit/concurrency not addressed | missing | litmus only | yes | partial | 8994eb7fc |

Soundness infrastructure (not a plan stage): unknown provenance -> unsupported-construct failure
(f2d9d7307); unsized places and memory intrinsics checked (ceae0ec77).

## Evidence that exists

- 57 litmus tests in `exp/alias/litmus`, each run under Kani `-Z aliasing-checks`, Miri
  `-Zmiri-tree-borrows`, and Miri Stacked Borrows (`exp/alias/bin/compare.sh`). At 77c5158e6:
  45 agree with Miri TB, 12 inconclusive (all pointers held in memory), 0 disagree.
- Same tests as `tests/expected/aliasing/*` (57 pass under compiletest at 77c5158e6).
- Full `expected` suite: 551 passed / 0 failed, at 816ce0a1c only (pass/fail, no perf).
- Perf: `exp/alias/bin/perf.sh` on 5-7 litmus harnesses (time, symex steps, VCCs; no memory, no
  solver time). Latest: perf-v14.txt.

## Missing evidence (from the plan)

1. Verus: spec + refinement proof of the monitor (`library/kani_core/src/aliasing.rs`) per stage.
2. LaTeX report.
3. Miri's own test suite (`tests/pass/tree_borrows`, `tests/fail/tree_borrows`,
   `tests/pass/stacked_borrows`, `tests/fail/stacked_borrows`, both-borrows tests) ported and run.
4. Full Kani regression suite with the flag on and off, with time and memory limits.
5. Kani perf suite (`tests/perf`, benchcomp) with and without the flag.
6. Pinning a Tree Borrows reference version (paper + Miri commit) for stage 6.

## Open items / notes

### Order agreed 2026-10-30
1. Correctness audit (external agent, prompt in exp/alias/audit_prompt.md).
2. Out-of-memory investigation of the 87 verify-std harnesses (Ch9, Ch6, Ch13); retry at 16 GB, one job.
3. Tags through `dyn`/fn-pointer calls, if not risky (see below).
4. RFC for Kani laying out the approach — write after 1 and 2 (and 3 if done).
5. Remaining stage 12.

### Indirect calls lose pointer tags (found 2026-10-30, Ch6 `non_null_check_from_raw_part_trait`)
- **2026-10-31 update.** Calls through `dyn` now pass tags (keyed by the trait method; vtable
  shims carry the same key), and function-pointer calls clear the buffer. Litmus tests
  `ok_dyn_mut_call`, `ub_dyn_mut_call` (Miri: UB), `ok_dyn_shared_call`, `ok_fn_pointer_call`.
- Still inconclusive, by decision (option (a), 2026-10-31): `&self` methods through `&dyn`. A shared
  reborrow of `dyn Trait` needs the concrete type's `UnsafeCell` bytes, which the instrumentation
  does not know, so it gives the unknown tag. This is what Ch6's harness hits. **Future work after
  the first Kani release:** carry the concrete type (from the unsizing coercion that created the
  trait object, or the vtable) to the reborrow so it can use the right cell mask. Rejected for now:
  treating all bytes as frozen (sound but false UB for interior-mutable trait objects).
- Function-pointer calls still pass no tags (future work: resolve candidate callees).
- Symptom: inconclusive ("do not know which reference this pointer was derived from") at the
  first access through `self` inside a method called through `&dyn Trait` or a function pointer.
- Reproducer: `exp/alias/shadow/dyn_call.rs`: `direct_call` verifies, `dyn_call` is inconclusive
  at `<S as T>::get` (`self.v`).
- Cause: `check_aliasing.rs` passes argument/return tags through the call buffer keyed by the
  callee's instance id, which it only knows for direct calls (`direct_callee`). A `dyn` or
  `fn`-pointer callee finds no matching key and gives its pointer arguments the unknown tag.
  Sound (inconclusive, never a pass), but blocks harnesses that use trait objects or callbacks.
- Fix sketch: at an indirect call, resolve the possible callees (vtable entries of the trait
  object's possible types, or all address-taken functions of the fn-pointer type) and push the tags
  keyed by "indirect call" plus the call's signature; a callee entered through such a call accepts
  them only if its id is in the candidate set recorded with the push. Must not let a different
  instrumented function consume the tags (unsound): check that no instrumented code runs between
  the push and the callee's entry (vtable shims, `FnOnce` shims). Add litmus tests (ok/ub through
  `dyn` and `fn` pointers) and run them under Miri.

- Shadow tags for pointers stored in memory (CBMC `__CPROVER_set_field/get_field`, kept in sync
  with stores and memcpy; performance risk from muxing over symbolic pointer targets). Deferred
  until after the full performance analysis.
- `strlen` is an unmodelled foreign C call: filed model-checking/kani#5055 (and commented on #2423);
  the CStr litmus tests use `from_bytes_with_nul_unchecked(slice::from_raw_parts(..))` instead.
- verify-std mode is untested with `-Z aliasing-checks` (local verify-rust-std checkout is on an
  older toolchain).

## Progress log

### 2026-10-23 (afternoon)

- Filed model-checking/kani#5055 (strlen via CBMC's built-in model) and commented on #2423.
- Performance matrix running (`perf/run_matrix.sh`; per-invocation 900 s / 6 GB, 4 threads; perf
  suite 2400 s). Measurement setup: compiletest runs from `perf/shadow`, whose `scripts/` wrap every
  `kani`/`cargo-kani` call to record wall time, peak RSS, exit status and `--verbose` output.
  - Caveat: `--verbose` makes 5 `kani`-suite tests crash in `print_stats` (`analysis.rs:29`, items
    without a body) with the flag on and off alike; `push_slow` runs out of memory at 6 GB. To
    check on main and file.
  - `kani` suite, flag off: 623 invocations, 722 s total, max 41.9 s, peak 5.6 GB.
  - `kani` suite, flag on (partial, 313 paired): wall median 13.8x (p90 27.6x, max 240x), RSS
    median 3.5x (max 47x), 128 inconclusive, 1 aliasing UB report (to investigate), 0 timeouts.
- Verus (branch `aliasing-verus`, worktree `kani-alias-verus`, not yet built by Kani):
  - Transition core extracted into `kani_aliasing_monitor!` (`library/kani_core/src/aliasing_monitor.rs`),
    verified in place by `library/kani_core/verus/aliasing_monitor.rs` (Verus 0.2026.10.18 via
    `exp/bin/verus-docker`, trixie image for z3's glibc).
  - Verified (no assume): `monitor_initialize` and `monitor_new_borrow` (stage 0-1: tree-shaped
    ancestry, alias/cell structure, retag spec), `monitor_access` (stages 2-7 and 9: Tree Borrows'
    per-node local/foreign transition table incl. protectors, conflicted, interior mutability,
    cell transparency), all preserving `monitor_wf`. 53 verified, 3 unproven functions remain
    (`monitor_expose`, `monitor_wildcard_candidate`, `monitor_return`; `monitor_dealloc` has no spec yet).
  - Mutation checks: single-tag validity check and dropped protector check are both rejected.
  - Soundness bugs found while writing the spec, fixed in the monitor: (1) accesses only checked
    the accessed tag, not every tag on its path; (2) cell tags took part in foreign updates and
    path checks; (3) stale bits of garbage-collected tags (exposed/valid) could make a dropped tag
    an allowed wildcard candidate; (4) `new_borrow` did not clear a reused slot's exposed bit.
- Miri corpus: `untrusted/miri-src/miri` @ 8922469, 165 borrow tests (pass/fail x
  tree/stacked/both), not ported yet.
- LaTeX report: not started.

### 2026-10-23 15:55 UTC
- Report skeleton: `report/report.tex` -> `report/report.pdf` (6 pages, texlive docker). Holds only
  existing results; everything else is a red PENDING marker. Facts cited (CBMC 6.11.0, Verus
  0.2026.10.18.7d82994, nightly-2026-10-21, 16 cores / 30 GB) checked against the machine.
- Miri corpus: `miri-corpus/port.py` ported all 165 borrow tests (pass/fail x both/tree/stacked)
  into `miri-corpus/ported/` (only change: `#[cfg_attr(kani, kani::proof)]` on main; utils
  redirected to a no-op stub of the borrow-state printers). 8 use threads, 41 permissive provenance.
  Runner `run_all.sh` / `run_one.sh` written, not yet run (waiting for the perf matrix so it
  doesn't perturb timings).
- Perf matrix: kani-on at 561/623 tests at 15:48.

### 2026-10-23 evening
- PR model-checking/kani#5058 (from branch fix-ub-in-futures-and-copy-test, off upstream/main):
  fixes aliasing UB in `kani::futures` (executor `&mut` held across poll + dangling
  `&mut tasks[i]` on reallocation) and in `tests/kani/Intrinsics/Copy/copy.rs`. Both confirmed by
  Miri TB+SB; fixed code clean under Miri. No Kani regression test: reallocation harness doesn't
  finish unwinding at unwind(20) in 15 min.
- Branch-only bug to fix on aliasing branch: rustc_infer `unreachable` panic with
  -Z aliasing-checks on tests/expected/function-contract/const_fn_with_effect.rs.
- Other branch bugs from the matrix: monitor globals not exempt from contract `modifies` checks
  ("var_14->protected is assignable"); instrumentation inside quantifier bodies crashes goto-cc.
- Matrix stopped on purpose before cargo-kani-on/perf (fix the above first). The machine froze once
  from an unlimited compiletest run; all runs now RUST_TEST_THREADS=4 + prlimit --as + timeout.
- Cost data (kani/expected/ui, all stages combined; not per stage): steps 14-18x, symex 28-37x,
  solver 4-9x; ~3800 s of the kani-on wall time is outside symex+solver and not yet attributed.
  Tag-overflow (64 tags) and lost provenance share one message, so the matrix can't yet say how
  many inconclusive results come from the 64-tag bound. TODO: distinct overflow message; profile
  the unattributed bucket; then decide on intra-function dead-tag discarding.

## verify-rust-std evaluation (requested 2026-10-23)
Goal: verify-rust-std#733. Run the existing Kani solutions of Ch6 (NonNull), Ch9 (Duration),
Ch11 (floats/ints), Ch14 (convert num), Ch13 (CStr, PR #638) and Ch26 (Rc, PR #582) with
-Z aliasing-checks: count harnesses proved / aliasing UB / inconclusive, and measure time and
memory against the same harnesses without the flag (same limits as the matrix).
Expected requirements (estimate from reading the APIs, to be confirmed by the runs):
- Ch9, Ch11, Ch14: few or no references to memory; stages 0-4 suffice.
- Ch6: raw<->reference conversions, copy/swap/replace (0-7, done); `&self` methods that read the
  pointer field go through memory -> need shadow tags (pointers stored in memory).
- Ch13: unsized references (done), `&[u8]`->`&CStr` casts, `clone_to_uninit` (copy intrinsics,
  done), `strlen` (kani#5055); caller-side obligation 3 = stages 2-6 plus a harness that uses the
  reference after the write.
- Ch26: `Cell` counters (stage 8), NonNull in heap structs (shadow tags), drop/dealloc as an
  access (stage 10, missing), into_raw/from_raw (stage 11).

## Miri corpus results (2026-10-23, Kani 87f481f36, Miri 8922469, nightly-2026-10-21)
165 tests; ground truth = Miri TB with the test's flags minus implicit-writes. Raw: miri-corpus/results.csv, logs/.
- agree: 41 pass/pass, 37 UB/UB.
- **Kani pass, Miri UB (SOUNDNESS GAPS): 26**
  - A. wildcard (17): a reborrow from a wildcard pointer returns the wildcard tag instead of a new
    node in a wildcard subtree, and wildcard accesses never apply the local transition to nodes
    that are ancestors of every candidate exposed tag (Miri wildcard.rs access_relatedness:
    total==local -> LocalAccess). Tests: illegal_{read,write}_despite_exposed*, wildcard/*.
  - B. retags missing (5): returned references (return_invalid_shr{,_option,_tuple}) and
    references inside aggregate arguments (pass_invalid_shr_{option,tuple}).
  - C. spec errors (2), both also in the Verus spec: conflicted must be set for protected Reserved
    even where not initialized (repeated_foreign_read_lazy_conflicted); a protected
    interior-mutable Reserved is disabled by a foreign write (reserved/cell-protected-write).
  - D. immutable statics (1): root of a non-mut static must be Frozen outside UnsafeCell bytes
    (mixed_mutability_static).
  - E. dealloc as write (1): illegal_dealloc1 (stage 10, known).
- Kani UB, Miri pass (false positives): 4 (int-to-ptr, unsafe_pinned, cell-lazy-write-to-surrounding,
  wildcard/reborrow) - to investigate.
- Kani inconclusive: 46 (27 Miri UB, 18 Miri pass, 1 Miri error); 26 involve heap/Box/Vec/Cell, 14
  function pointers/dyn/transmute.
- Other Kani failures 9 (threads / unsupported constructs), compile errors 2 (`core::` paths in
  single-file mode), Miri error 1.

### 2026-10-24: Miri-aligned monitor (fixes 1-5) and new Verus proof
- Monitor rewritten around `monitor_apply` (local/foreign masks); Miri `perms.rs` transitions
  (4 spec rules fixed: conflicted without init, conflicted child write without init, protected
  Active foreign read -> UB, no protected ReservedIM), Miri `NewPermission` (outside-range perms
  from Freeze, !Unpin &mut/Box not retagged, weak/strong protectors), wildcard trees + Miri
  `access_relatedness` (definitely-local transitions), protector-end access with Miri's
  `min_exposed_child` skip, dealloc = write + strong-protector check, GC keeps exposed tags.
  Sound fallbacks (ACCESS_UNKNOWN_WILDCARD -> unsupported): Miri's children-first candidate
  refinement, protector end of a wildcard-tree tag.
- Compiler: retags at `Use(_, WithRetag::Yes)` and of every reference/Box in arguments (enum
  variants guarded by discriminant), Box/NonNull tags (pattern types), no retag inside
  MaybeDangling/ManuallyDrop/coroutines, protector ends at return, dealloc tag, reads check
  protectors; driver passes -Zmir-opt-level=0 with -Z aliasing-checks (optimizations erase
  retags, e.g. returned reborrows). Kani's prebuilt std is still optimized MIR (TODO sysroot).
- Verus: 114 verified, 0 errors, no assume/admit/external_body; mutation check 30/30 killed by
  proof failures (incl. each old spec bug reverted).
- Miri corpus (165): missed UB 26 -> 3 (before mir-opt-level=0 and the protector-end fix), agree
  UB 37 -> 56, false positives 4 -> 2. Rerun pending.

## 2026-11-02: Ch13 cost driver 1, Ch6 copy harnesses
- Cost driver found on the Ch13 reduction (expensive/ch13/r3): 47% of symex steps were CBMC
  shadow-memory initialization for locals of uninstrumented functions (aliasing model, Kani fns).
  Fix (kani-alias, uncommitted at time of writing): hide non-address-taken, non-dropped locals of
  functions `is_instrumented` rejects; dropped locals now always keep shadow memory (drop glue
  gets their address). c3.rs: symex 121 s -> 37 s, total 208 s -> 97 s, still verified.
  Aliasing expected suite 76/76 with it.
- ch13-on-flag finished on the OLD build: 12 harnesses recorded, all CBMC out of memory at 12 GB.
- ch6-on-flag compiled with the NEW build (hidden model locals). Early results: copy_from,
  copy_from_nonoverlapping, copy_to report aliasing UB. Confirmed with Miri TB
  (expensive/ch6-copy/m): two pointers from one PointerGenerator; the second any_in_bounds
  reborrows the generator (foreign read over all 16 bytes) and freezes the first pointer if it was
  initialized; overlapping placements disable it. Harness/PointerGenerator usage issue, not std.
- 8-byte Ch13 reduction (expensive/ch13/r8, c.rs) with hidden model locals: VERIFIED in 218 s,
  3.1 GB peak (symex 81 s, 1.02M steps). Before the fix: out of memory at 4 GB after 398 s.
- PointerGenerator fix opened as model-checking/kani#5108 (branch ptr-generator-aliasing,
  worktree kani-ptrgen). Pending after Ch6 frees memory: full regression, verify-rust-std run
  with it, end-to-end check (aliasing-core + 6dc6fac81 on the three Ch6 copy harnesses).
- ch6-on-flag FINAL (build = 0ea61252f + uncommitted hidden-model-locals change; meta.txt only
  names the commit): 90/96 verified (incl. 2 should_panic), 3 aliasing UB (copy_from,
  copy_from_nonoverlapping, copy_to; Miri-confirmed, PointerGenerator, #5108), 1 inconclusive
  (from_raw_part_trait, unknown tag, same as before), 2 timeouts at 900 s (check_add,
  check_read_unaligned). 0 out of memory (old build: 64/92 OOM). Median 158 s, max 815 s, peak
  11.2 GB, total 4.5 h with 2 jobs.
- Started ch13-on-hide16 (new build, JOBS=1, CBMC 16 GB, harness timeout 1800 s).
- 2026-11-03: ch13-on-hide16 STOPPED by request: 2 real out-of-memory results at 16 GB
  (index_range_from, strlen_contract), 4 killed by the kernel because another workload (docker
  `kanirev`) exhausted the machine. Ch13 deferred, to tackle together with Ch26.
- Committed the cost fix as 74e9c2294 (+ 8d8983dec removing stray long-type files), pushed.
- Blind spots, stage 12 items and the CBMC-release merge blocker are tracked in FUTURE_ISSUES.md
  (to become GitHub issues when the Kani PR goes out).
- Top-50-crates experiment: agent prompt in crates50/AGENT_PROMPT.md.
- #5108 merged upstream (9b1ec73bb); cherry-picked into aliasing-core as 54552f786.
  ch6-open-ptrgen: copy_from, copy_to, copy_from_nonoverlapping, copy_to_nonoverlapping all
  VERIFIED (329-423 s, 5.7-7.4 GB). from_raw_part_trait still inconclusive = `&dyn` &self call
  (expensive/ch6-rawpart/r.rs). Ch6 now 93/96: 2 timeouts + 1 dyn blind spot.
- RFC opened as model-checking/kani#5111 (branch rfc-aliasing-checks, worktree kani-rfc).
  Before the implementation PR: refresh docs/src/reference/experimental/aliasing-checks.md
  (still says pointers in memory have unknown tags) and rerun Ch11/Ch14 on the current build.
