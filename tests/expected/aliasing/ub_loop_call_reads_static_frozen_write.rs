// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract writes through a mutable reference created before it, and calls a
//! function that takes no pointer and reads the static the reference points to. The read
//! freezes the reference, so writing through it in the next iteration is undefined behavior:
//! the state at the loop head keeps the reference valid but must let it be frozen.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

#[inline(never)]
fn peek() -> i32 {
    unsafe { S }
}

#[kani::proof]
fn ub_loop_call_reads_static_frozen_write() {
    let ps: *mut i32 = &raw mut S;
    let r: &mut i32 = unsafe { &mut *ps };
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &sum, ps)]
    while i < 2 {
        *r = 1;
        sum = sum.wrapping_add(peek());
        i += 1;
    }
}
