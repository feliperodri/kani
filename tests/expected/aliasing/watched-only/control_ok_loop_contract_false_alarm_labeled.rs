// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A false alarm under a loop contract, with its label. The loop's body may write through `p`, a
//! foreign write for `r`, but never does (`i > 10` never holds), so the program has no undefined
//! behavior (Miri). The loop head's summary follows the accesses the loop may make, not the values
//! that guard them, so it admits `r` disabled, and the write after the loop is reported, with the
//! loop's label: Kani's proof does not cover reports after the head of a loop with a contract, and
//! the message says that the report may be a false alarm. The harness still fails. It does not
//! admit `r` frozen: the loop's only write goes through `p`, whose every use is exact, so it makes
//! active only the borrows above `p`, none of which is `r`, and `r` can be frozen only once active.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn control_ok_loop_contract_false_alarm_labeled() {
    let mut x = 0u8;
    let p = &raw mut x;
    let r = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    while i < 3 {
        if i > 10 {
            unsafe { *p = 5 };
        }
        i += 1;
    }
    *r = 2;
}
