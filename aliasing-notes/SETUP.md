# Setting up a machine for the aliasing work

Everything below uses environment variables instead of fixed paths. Pick a work directory and
export these once (for example in `~/.bashrc`):

```bash
export WORK=$HOME/aliasing                 # any empty directory
export KANI_DIR=$WORK/kani                 # this branch
export KANI_PORT=$WORK/kani-port           # this branch ported to verify-rust-std's pinned Kani
export CBMC_SRC=$WORK/cbmc                 # CBMC 6.11.0 with the two patches in cbmc/
export CBMC_DIR=$CBMC_SRC/build/bin        # its cbmc and goto-instrument
export VSTD_ROOT=$WORK/vstd                # verify-rust-std checkouts used by tracker/
```

## 1. Kani with the aliasing checks

```bash
mkdir -p $WORK && cd $WORK
git clone https://github.com/feliperodri/kani.git kani && cd kani
git remote add upstream https://github.com/model-checking/kani.git && git fetch upstream
git checkout aliasing-core
git submodule update --init --recursive
cargo build-dev            # installs the toolchain from rust-toolchain.toml on first use
```

Check it: `PATH=$CBMC_DIR:$PATH cargo run -p compiletest -- --suite expected --mode expected
--force-rerun aliasing` (68 tests pass), with the limits from "Resource limits" below.

## 2. CBMC

The checks need CBMC 6.11.0 plus two patches, both also upstream PRs:

- `cbmc/0002-simplify-pointer-typed-shadow.patch`: fold casts of constant pointers to integers,
  so that shadow memory of pointer-typed objects stays constant in symex (diffblue/cbmc#9238,
  merged into `develop` after 6.11.0).
- `cbmc/0001-dfcc-infer-loop-assigns-skip-uninstrumented.patch`: DFCC's loop-assigns inference
  skips functions that are not instrumented (`__VERIFIER_*`, `__CPROVER_*`), which the
  loop-contract support needs (diffblue/cbmc#9392, open).

```bash
cd $WORK && git clone --branch cbmc-6.11.0 --depth 1 https://github.com/diffblue/cbmc.git cbmc
cd cbmc && git apply $KANI_DIR/aliasing-notes/cbmc/*.patch
cmake -S . -Bbuild -DCMAKE_BUILD_TYPE=Release -DWITH_JBMC=OFF -Dsat_impl="minisat2;cadical"
cmake --build build -j4 --target cbmc goto-cc goto-instrument goto-synthesizer
```

Kani finds `cbmc` and `goto-instrument` on `PATH`: put `$CBMC_DIR` first when running Kani with
the checks. On Amazon Linux 2 (glibc 2.26) the build needs gcc10, a static link and three more
workarounds; ask for the recipe if you are on that platform.

Optional: diffblue/cbmc#9525 (non-constant size for DFCC's object-id sets) makes contract
harnesses much cheaper at 16 object bits, but barely matters at verify-rust-std's 12.

## 3. verify-rust-std and the ported Kani

verify-rust-std pins a Kani commit and Rust nightly (`tool_config/kani-version.toml`,
`rust-toolchain.toml`), and Kani must be built for the same nightly as the library it verifies.
Port this branch onto the pinned commit, locally only (never push it):

```bash
cd $WORK && git clone https://github.com/model-checking/verify-rust-std.git vstd-src
PIN=$(grep commit vstd-src/tool_config/kani-version.toml | cut -d'"' -f2)
cd $KANI_DIR && git worktree add --detach $KANI_PORT $PIN
cd $KANI_PORT && git checkout -b aliasing-port
git cherry-pick $(git rev-list --reverse upstream/main..aliasing-core -- . ':!aliasing-notes')
git submodule update --init --recursive && cargo build-dev
```

If a commit doesn't apply or build on the older nightly, the usual cause is a rustc API change
(e.g. the commit "adapt to nightly-2026-11-19"): revert or adapt it on the port only.

The tracker expects one or more verify-rust-std worktrees under `$VSTD_ROOT`, named as in
`tracker/challenges.tsv` (`vstd-main`, and `vstd-prs` with the open solution PRs applied):

```bash
mkdir -p $VSTD_ROOT && cd $WORK/vstd-src
git worktree add --detach $VSTD_ROOT/vstd-main origin/main
git worktree add --detach $VSTD_ROOT/vstd-prs origin/main
(cd $VSTD_ROOT/vstd-prs && for p in 582 639; do gh pr diff $p -R model-checking/verify-rust-std | git apply; done)
for d in $VSTD_ROOT/*; do (cd $d && git submodule update --init --recursive --depth 1); done
```

## 4. Rerunning the tracker

```bash
cd $KANI_DIR/aliasing-notes/tracker
export KANI=$KANI_PORT
setsid nohup bash bin/campaign.sh > campaign.log 2>&1 < /dev/null &   # resumable; touch STOP to stop
python3 -I bin/report.py                                              # regenerates REPORT.md
```

`bin/campaign.sh` reads `challenges.tsv` and `lists/ch<N>.txt` (full harness names). To refresh
the lists, run `kani list` on each worktree as in `bin/start.sh`. New runs go to `runs/`; move or
delete the old `runs/` first if you want a clean report.

## 5. Miri and Soteria comparisons

- `validation/miri/compare.sh <kani dir> <test.rs>...` and `validation/miri-corpus/run_one.sh`
  need `nightly-2026-10-21` with Miri: `rustup toolchain install nightly-2026-10-21 -c miri`.
- `validation/soteria/` ran Soteria in Docker (`docker/Dockerfile`, `docker/build.sh`); the job
  files use `/work` as the container mount of the work directory.

## Resource limits

Never run Kani, compiletest or CBMC without limits: an unlimited `compiletest` froze a 30 GB
machine once. Use `prlimit --as=$((12*1024**3))` and `timeout`, at most 2 parallel jobs
(`RUST_TEST_THREADS=2`, `-j 2`), and 14 GB for one harness at a time with the aliasing checks.
Start long runs with `setsid nohup ... < /dev/null &` and write results as they come.
