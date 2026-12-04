// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract calls a function that takes no pointer and writes a static with
//! `ptr::write`, an intrinsic call rather than an assignment, and reads it. The write disables a
//! reference created before the loop, which the next iteration reads through: the reads of the
//! callee must not make the state at the loop head keep the reference valid.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

#[inline(never)]
fn reset() -> i32 {
    unsafe {
        let old = S;
        std::ptr::write(&raw mut S, 7);
        old
    }
}

#[kani::proof]
fn ub_loop_call_ptr_write_static() {
    let ps: *mut i32 = &raw mut S;
    let r: &i32 = unsafe { &*ps };
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &sum, ps)]
    while i < 2 {
        sum = sum.wrapping_add(*r).wrapping_add(reset());
        i += 1;
    }
}
