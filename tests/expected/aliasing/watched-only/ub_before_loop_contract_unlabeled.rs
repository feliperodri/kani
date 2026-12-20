// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! Undefined behavior before a loop with a contract (Miri: UB): no over-approximation precedes the
//! report, so it carries no label, and the check with the loop's label passes.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ub_before_loop_contract_unlabeled() {
    let mut x = 0u8;
    let p = &raw mut x;
    let r = unsafe { &mut *p };
    unsafe { *p = 1 };
    *r = 2;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    while i < 3 {
        i += 1;
    }
}
