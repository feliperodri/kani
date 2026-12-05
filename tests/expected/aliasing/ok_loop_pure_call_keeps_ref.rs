// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A reference created before a loop with a contract is read in every iteration, and the loop
//! calls functions that only compute on integers: nothing else reaches the reference, so the
//! state at the loop head keeps it valid.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn step(i: u8) -> u8 {
    i.wrapping_add(1)
}

#[kani::proof]
fn ok_loop_pure_call_keeps_ref() {
    let a: i32 = 3;
    let r: &i32 = &a;
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &sum)]
    while i < 2 {
        sum = sum.wrapping_add(*r);
        i = step(i);
    }
}
