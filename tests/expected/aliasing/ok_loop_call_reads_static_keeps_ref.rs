// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract reads through a reference created before it, and calls a function
//! that takes no pointer and only reads the static the reference points to. A read never
//! disables a reference, so the state at the loop head must keep it valid: reading through it
//! in the next iteration is fine.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

#[inline(never)]
fn peek() -> i32 {
    unsafe { S }
}

#[kani::proof]
fn ok_loop_call_reads_static_keeps_ref() {
    let ps: *mut i32 = &raw mut S;
    let r: &mut i32 = unsafe { &mut *ps };
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &sum)]
    while i < 2 {
        sum = sum.wrapping_add(*r).wrapping_add(peek());
        i += 1;
    }
}
