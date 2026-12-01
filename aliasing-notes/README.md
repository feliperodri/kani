# Aliasing checks: working notes

Context for the `-Z aliasing-checks` work on this branch, kept next to the code so that it isn't
lost. Nothing in this directory is meant for upstream: drop it when the work is split into PRs
(see `plans/PR_PLAN.md`). Scripts take their inputs from environment variables (see `SETUP.md`); data files record
what was run.

## Start here

- `SETUP.md`: how to set up another machine (Kani, patched CBMC, verify-rust-std, the tracker).
- `CLAUDE-CONTEXT.md`: the context and rules for a new working session.
- `cbmc/`: the two CBMC patches the checks need.

## Plans and status

- `plans/PLAN.md`: the staged plan (per stage: Kani implementation, Verus refinement proof, Miri
  differential tests, regressions, performance, report).
- `plans/STATUS.md`: where each stage's gates stand.
- `plans/PR_PLAN.md`: how the branch splits into PRs for model-checking/kani, and their external
  dependencies (CBMC PRs, releases).
- `plans/FUTURE_ISSUES.md`: follow-ups to file when the instrumentation PR opens.
- `plans/contracts-design.md`: the design for function and loop contracts (loop-head
  abstraction, spec mode).
- `plans/vecdeque-ch25-report.md`: the aliasing checks on the Challenge 25 (`VecDeque`) proofs,
  and the CBMC crash on symbolic-size buffers.
- `plans/dfcc-object-set-cost.md`: why contract harnesses got expensive at 16 object bits, and the
  CBMC fix (diffblue/cbmc#9525). At verify-rust-std's 12 object bits it barely matters.

## Results on the challenge solutions

`tracker/REPORT.md` is the overview: for each challenge solution listed in
model-checking/verify-rust-std#733 (Ch2, Ch6, Ch9, Ch11, Ch13, Ch14, Ch26) and Ch29 (#639), the
number of harnesses and their outcomes without and with `-Z aliasing-checks`, then per challenge
the failures grouped by message and the cost (CBMC time and peak memory). It was produced with
the branch ported to verify-rust-std's pinned Kani (`53cb5317`, nightly-2026-11-12), on
verify-rust-std main `d6775ffa10a` with #582 and #639 applied.

- `tracker/runs/<label>/`: per run, `results.csv` (one row per harness), `meta.txt`,
  `total.time` and `cbmc.tsv` (wall time, peak RSS and exit status of every CBMC process). The raw
  `kani.log` files aren't kept here (130 MB).
- `tracker/lists/`: the harnesses of each challenge. `tracker/bin/`: the campaign scripts and
  `report.py`, which regenerates `REPORT.md` from `runs/`.

## Validation against other tools

- `validation/miri/`: litmus tests compared against Miri's Tree Borrows (`compare.sh`), test
  generation (`gen_tests.py`), and the per-test cost script (`perf.sh`).
- `validation/miri-corpus/`: Miri's own aliasing tests ported to Kani harnesses (`port.py`), the
  runners, and the results per Kani build (`results-*.csv`, `perf*.csv`, `EXTENDED.md`).
- `validation/soteria/`: the comparison with Soteria (giltho/soteria, Tree Borrows on by default):
  the corpus sources, job lists, results and analysis scripts, and the Docker setup.
