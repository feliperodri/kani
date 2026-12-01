# Context for a new working session

Read this, then `README.md`, `plans/STATUS.md`, `plans/PR_PLAN.md` and `tracker/REPORT.md`,
before changing anything.

## What this is

`-Z aliasing-checks`: a Tree Borrows aliasing model for Kani, aimed at the verify-rust-std
challenges' "Mutating immutable bytes" requirement (model-checking/verify-rust-std#733).

- RFC: model-checking/kani#5111 (branch `rfc-aliasing-checks`).
- PR 1, the monitor and its Verus proof: model-checking/kani#5120 (branch `aliasing-monitor-verus`).
- Everything else lives on this one branch, `aliasing-core`. Keep it to one feature branch, plus
  the branches of open PRs; split into PRs only when Felipe says so (`plans/PR_PLAN.md`).
- CBMC dependencies: diffblue/cbmc#9238 (merged, unreleased), #9392 (open), see `SETUP.md`.
  Related CBMC issues filed during this work: #9519, #9520, #9521, #9522; #9525 (DFCC object-set
  cost).

## Where things stand (2026-12-01)

`tracker/REPORT.md`: no challenge solution shows an aliasing violation. Ch9, Ch11 and Ch14 fully
verify with the checks. The others mostly fail as inconclusive (a pointer whose origin the checks
don't know), out of memory, or CBMC's `value_set.cpp:1595` invariant (symbolic-size buffers).
Next step agreed: analyse the failures per challenge, starting with Ch29 (verify-rust-std#639),
to make the checks cheaper while keeping them sound.

## Rules Felipe set

- Soundness first: Kani must never report success for code it couldn't check. Lost provenance
  is reported as inconclusive (an unsupported check at the tracked byte), never passed.
- Don't open PRs, post reviews, or file issues without asking. Don't post on rust-lang
  repositories. Pushing this branch to the fork is fine at any time.
- Write for humans (PR descriptions, issues, comments, commit messages): lead with why, value,
  risk and where input is wanted; don't inventory the diff. No em dashes.
- Always limit runs (see `SETUP.md`, "Resource limits"); long runs with `setsid nohup`.
- Results must be verified before they're reported, and reported plainly, including what wasn't
  run.

## Lessons that cost time

- Allocate a borrow tag on every borrow, not only when it covers the tracked byte: a symbolic tag
  counter made everything about 5 times slower.
- Kani replaces `offset` with `KaniModel::Offset` before the instrumentation passes and calls it
  through a local of fn-item type: resolve callees from `func.ty(locals)`, not from constants.
  Intrinsics with fallback bodies resolve as `InstanceKind::Item`; use `FnDef::as_intrinsic()`.
- Model functions in `kani_core` must not use closures or helper functions: they get instrumented
  and recurse forever through `aliasing_return`.
- Protectors need a per-tag "initialized at the tracked byte" bit (Tree Borrows lazy
  initialization), or tags of other allocations trigger spurious protector violations.
- CBMC shadow memory: fields hold at most 8 bits per byte; `__CPROVER_field_decl_*` must stay
  bodiless (exclude them from `--generate-function-body`) and must not execute; hidden symbols get
  no shadow memory; the type filter silently falls back to another object's shadow for some views
  (a `u8***` view reaches all); `get_field` doesn't normalize descriptors; DFCC adds write-set
  arguments to `set_field`/`get_field` calls outside `__VERIFIER*` functions. Use
  `cbmc --program-only` to see whether a value stays constant in symex.
- DFCC's object-id-indexed write sets cost about `2^object_bits` per write check, because CBMC
  flattens constant-size arrays (diffblue/cbmc#2018); keep `--object-bits 12` as verify-rust-std
  does, or use the #9525 patch. `--arrays-uf-always` is not a fix (#9519 to #9522).
- compiletest caches results: pass `--force-rerun` when measuring.
