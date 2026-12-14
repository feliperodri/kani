// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A `Cell` exposed before a loop with a contract, then an ordinary aliasing violation after the
//! loop: a write through `a` disables `b`, and `b` is read. Miri: UB. A loop head that rejects
//! every state with an exposed `Cell` would make everything after it unreachable.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

use std::cell::Cell;

#[kani::proof]
fn control_ub_cell_exposed_before_loop_contract() {
    let mut x: u32 = 1;
    let c: &Cell<u32> = Cell::from_mut(&mut x);
    let _ = c as *const Cell<u32> as usize;
    let mut y: u32 = 2;
    let a = &raw mut y;
    let b: &mut u32 = unsafe { &mut *a };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i)]
    while i < 2 {
        i += 1;
    }
    unsafe { *a = 3 };
    let _v = *b;
}
