// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! The control for `ub_loop_call_reads_static_frozen_write`: the mutable reference is written
//! before the loop, and the loop only reads through it while a function it calls reads the
//! static. The callee's reads freeze the reference, and reading through a frozen reference is
//! fine.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

#[inline(never)]
fn peek() -> i32 {
    unsafe { S }
}

#[kani::proof]
fn ok_loop_call_reads_static_frozen_ref() {
    let ps: *mut i32 = &raw mut S;
    let r: &mut i32 = unsafe { &mut *ps };
    *r = 3;
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &sum)]
    while i < 2 {
        sum = sum.wrapping_add(peek()).wrapping_add(*r);
        i += 1;
    }
}
