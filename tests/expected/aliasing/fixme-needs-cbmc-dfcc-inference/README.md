# Tests that need CBMC's loop-assigns inference not to inline the aliasing model

CBMC's contract instrumentation (DFCC) infers a loop's write set by inlining every call in the
harness, including the aliasing checks' model, which costs more memory than CI has, and by an
alias analysis that the model's calls make imprecise. These tests pass with a CBMC that includes
[diffblue/cbmc#9392](https://github.com/diffblue/cbmc/pull/9392), whose inference summarizes the
functions it does not instrument (`__CPROVER_*`, `__VERIFIER_*`) instead. It is merged, but no CBMC
release contains it yet (the latest is 6.11.0). The `fixme` in the directory name makes
compiletest skip them; move them back to `tests/expected/aliasing` once Kani's CBMC version
includes that change.
