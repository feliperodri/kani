// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! As `ub_loop_call_writes_static`, with the write two calls deep behind a function that takes
//! and returns integers, and a shared reference that the write disables.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

#[inline(never)]
fn store(v: i32) {
    unsafe { S = v };
}

#[inline(never)]
fn step(i: u8) -> u8 {
    store(i as i32);
    i + 1
}

#[kani::proof]
fn ub_loop_nested_call_writes_static() {
    let ps: *mut i32 = &raw mut S;
    let r: &i32 = unsafe { &*ps };
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &sum, ps)]
    while i < 2 {
        sum = sum.wrapping_add(*r);
        i = step(i);
    }
}
