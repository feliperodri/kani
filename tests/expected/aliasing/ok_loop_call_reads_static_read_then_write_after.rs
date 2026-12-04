// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract reads through a mutable reference created before it, and calls a
//! function that takes no pointer and only reads the static the reference points to. The
//! reference is written after the loop. Reads, local or foreign, leave an unprotected Reserved
//! reference Reserved, so the state at the loop head must not let it become Active and then
//! Frozen: the write after the loop is fine.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

#[inline(never)]
fn peek() -> i32 {
    unsafe { S }
}

#[kani::proof]
fn ok_loop_call_reads_static_read_then_write_after() {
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
    *r = 9;
}
