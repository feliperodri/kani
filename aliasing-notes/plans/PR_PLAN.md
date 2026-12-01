# Aliasing checks: PR plan for model-checking/kani

Source branch: `feliperodri/kani:aliasing-contracts` (worktree `kani-alias`). RFC:
[#5111](https://github.com/model-checking/kani/pull/5111), section "Implementation plan".

| # | PR | Contents | Depends on | Merge gate | Status |
|---|---|---|---|---|---|
| 1 | Tree Borrows monitor and its Verus proof | `library/kani_core/src/aliasing_monitor.rs`, `library/kani_core/verus/` (proof, README), `.github/workflows/verus.yml`, `mod aliasing_monitor;` in `kani_core` | none | review; Verus job green | **Open: [#5120](https://github.com/model-checking/kani/pull/5120)** (branch `aliasing-monitor-verus`, e36f4f9bf) |
| 2 | Instrumentation (`-Z aliasing-checks`) | `kani-compiler/.../transform/check_aliasing.rs`, `transform/{mod,body}.rs`, `kani_functions.rs`, codegen hooks/function/operand changes, `library/kani_core/src/aliasing.rs` (state, wrappers), `kani_metadata` unstable feature, `kani-driver` (shadow-memory field declarations, flag), `docs/src/reference/experimental/aliasing-checks.md`, `tests/expected/aliasing/`, `tests/script-based-pre/cargo_autoharness_aliasing` | 1 | CBMC release with diffblue/cbmc#9238 and Kani's pin moved to it (Felipe); full regression with the flag off; refreshed docs | to prepare |
| 3 | Contracts | loop-head abstraction (`aliasing_loop_entry/head/roots`, `monitor_loop_head`), spec mode, `HarnessMetadata::checks_state` and `--nondet-static-exclude`, macro changes (invariant closure marker, clause guard drop), `generated_loop_modifies` merge, contract tests | 2 | CBMC release with diffblue/cbmc#9392; fix the access-roots precision issue below | to prepare |
| 4+ | Follow-ups, one issue and PR each | tags through `&dyn` and function pointers; multi-element copies; transmutes through bytes; `UNDETERMINED` result; aliasing predicates for invariants | 2 or 3 | — | issues to file when PR 2 opens (FUTURE_ISSUES.md) |

## Before PR 2

1. Refresh `docs/src/reference/experimental/aliasing-checks.md`: shadow tags (it still says pointers
   in memory have unknown tags), 8 call-argument tags, panic-only code, tag reclaiming.
2. Run the full regression suite with the flag off (no behavior change for existing users) and
   Kani's perf suite, on one build.
3. Rerun the Miri corpus on the current build (the last full run is from 0e902a603), with the
   `-Zmiri-tree-borrows-no-precise-interior-mut` flag fixed in `miri-corpus/run_one.sh`.
4. Decide how to split PR 2 if reviewers ask (e.g. shadow tags separately); today they share the
   pass.

## Before PR 3

1. Access roots: any call inside a loop with a contract restricts the roots to the root tag, so
   loops that call functions (e.g. `p.add(i)`) report spurious violations under a contract (found
   by the paper's running example, `paper/example/old-add-variant/`).
2. Check whether diffblue/cbmc#9393 affects state the monitor's functions write through loaded
   pointers.

## External dependencies

- diffblue/cbmc#9238 (merged, unreleased): needed by PR 2.
- diffblue/cbmc#9392 (open): needed by PR 3.
- diffblue/cbmc#9393 (issue): unsoundness in CBMC's loop write-set inference for uninstrumented
  functions; not a blocker for the borrow state, which the loop head replaces.
