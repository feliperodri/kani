# Aliasing checks litmus tests

Each test was also run under Miri, with `-Zmiri-tree-borrows` and with Stacked Borrows. The file
name says what Miri reports (the directories hold tests with several files, named the same way):

- `ok_*`: no undefined behavior under either model.
- `ub_*`: undefined behavior under both models.
- `sb_only_*`: undefined behavior under Stacked Borrows only; Kani follows Tree Borrows and
  verifies them.
- `tb_only_*`: undefined behavior under Tree Borrows only (Stacked Borrows accepts them); Kani
  follows Tree Borrows and reports them.
- `control_*` and `ctl_*`: regression controls. The checks already decided them correctly
  before the fix that added them; they pin down what that fix must keep. After the prefix, `ok_`,
  `ub_`, `sb_only_` and `unsupported_` say what Miri reports as above; for the others the test's
  comment says.
- `unsupported_*`: no undefined behavior under either model, but beyond what the checks can
  model (for example more live tags than they have). They fail as unsupported and must never
  verify.

Where Kani cannot follow a pointer's provenance, the `.expected` file records the inconclusive
"Kani's aliasing checks do not know which reference this pointer was derived from" failure.
These change as the checks follow more pointers.
