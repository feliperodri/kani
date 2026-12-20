// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! Undefined behavior after a loop with a contract (Miri: UB): the report is computed from the
//! loop head's summary of the states the iterations may reach, which the proof's no-false-alarm
//! theorem does not cover, so its message says that it may be a false alarm, and the check without
//! the label passes.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ub_after_loop_contract_labeled() {
    let mut x = 0u8;
    let p = &raw mut x;
    let r = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    while i < 3 {
        i += 1;
    }
    unsafe { *p = 1 };
    *r = 2;
}
