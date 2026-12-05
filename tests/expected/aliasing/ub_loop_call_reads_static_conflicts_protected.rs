// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A function whose mutable reference argument points to a static runs a loop with a contract
//! that calls a function that takes no pointer and reads the static. The argument is protected
//! while the function runs, so the foreign read makes its Reserved permission conflicted, and
//! writing through it after the loop is undefined behavior. No write of the loop is local to
//! the argument, so it stays Reserved at the loop head, but the state there must still let it
//! be conflicted.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

#[inline(never)]
fn peek() -> i32 {
    unsafe { S }
}

#[inline(never)]
fn count_then_write(r: &mut i32) -> i32 {
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &sum)]
    while i < 2 {
        sum = sum.wrapping_add(peek());
        i += 1;
    }
    *r = 1;
    sum
}

#[kani::proof]
fn ub_loop_call_reads_static_conflicts_protected() {
    let ps: *mut i32 = &raw mut S;
    let _ = count_then_write(unsafe { &mut *ps });
}
