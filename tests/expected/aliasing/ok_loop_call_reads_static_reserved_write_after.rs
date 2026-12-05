// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract calls a function that takes no pointer and only reads the static that
//! a mutable reference created before the loop points to. The loop never uses the reference,
//! which is written after the loop. A foreign read leaves an unprotected Reserved reference
//! Reserved, and only a local write makes it Active, so the state at the loop head must not let
//! it become Active and then Frozen: the write after the loop is fine.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

#[inline(never)]
fn peek() -> i32 {
    unsafe { S }
}

#[kani::proof]
fn ok_loop_call_reads_static_reserved_write_after() {
    let ps: *mut i32 = &raw mut S;
    let r: &mut i32 = unsafe { &mut *ps };
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &sum)]
    while i < 2 {
        sum = sum.wrapping_add(peek());
        i += 1;
    }
    *r = 5;
}
