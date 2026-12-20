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
  model (for example more exposed pointers than they have exposure slots). They fail as
  unsupported and must never verify.

One test does not match its name under Stacked Borrows: `ok_black_box_intrinsic_no_copy` is
undefined behavior under Stacked Borrows only, so by the names above it is an `sb_only_` test.
Its `black_box` call retags `r` as a unique reborrow, which pops `raw`, and `raw` writes afterwards.
Tree Borrows accepts it, and Kani verifies it.

The expected results are those of the watched-tag monitor, the monitor `-Z aliasing-checks`
runs: it follows the tracked byte's tags in slots (the watched tag, a protected tag and `k`
exposure slots, three by default, `KANI_ALIASING_EXPOSE_SLOTS`), with no bound on the number of
tags. With the tag-table monitor, kept for comparison runs (`KANI_ALIASING_MONITOR=table`), the
tests that need more than its 64 tags fail as unsupported: `ok_ret_capacity_on_one_path`,
`ub_ret_capacity_on_one_path`, `ub_unmodeled_protector_capacity`,
`ub_unmodeled_protector_capacity_mut_cell` and `ok_unpin_reborrow_loop_capacity`. The tests in
`watched-only/` check rules that only the watched-tag monitor has (after the head of a loop with a
contract, pointers created from integers make later results undecided); the tag table decides them
differently, so compiletest ignores them when `KANI_ALIASING_MONITOR=table`.

A few `ub_*` programs use Kani's internals to turn the checks off, which only Kani's own code may
do: their `.expected` files record the compile error (a private function, a `kanitool` attribute
written by hand) or the failure as unsupported (the clause guard called outside the contract
macros).

Where Kani cannot follow a pointer's provenance, the `.expected` file records the inconclusive
"Kani's aliasing checks do not know which reference this pointer was derived from" failure.
These change as the checks follow more pointers.

A report of undefined behavior after the head of a loop with a contract says that it may be a false
alarm: it is computed from the loop head's summary of the states the iterations may reach, which
Kani's proof does not cover. `watched-only/control_ok_loop_contract_false_alarm_labeled` is such a
false alarm: Miri accepts it, and Kani fails with the labeled report. The tests in `watched-only/`
whose names end in `_labeled`, `_unlabeled` or `_pruned` check which reports carry the label, and
that an execution gives no report after its first.
