// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract reads a reference created before it in every iteration and calls
//! `unwrap` and a function that reads a constant table. What they access beyond their arguments
//! is on their panic paths, which never return to the loop, or immutable, so the reference
//! stays valid.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

const TABLE: &[u8; 4] = &[1, 1, 1, 1];

#[inline(never)]
fn step(i: u8) -> u8 {
    i + TABLE[(i & 3) as usize]
}

#[kani::proof]
fn ok_loop_unwrap_keeps_ref() {
    let mut x: i32 = 5;
    let r: &mut i32 = &mut x;
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 4 && i % 2 == 0)]
    #[kani::loop_modifies(&i, &sum)]
    while i < 4 {
        sum = sum.wrapping_add(*r);
        i = step(i);
        i = i.checked_add(1).unwrap();
    }
    *r = sum;
}
