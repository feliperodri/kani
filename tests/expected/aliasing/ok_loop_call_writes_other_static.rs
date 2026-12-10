// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! The control for `ub_loop_call_writes_static`: the function that the loop calls writes
//! another static, so the reference created before the loop stays valid across iterations.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;
static mut T: i32 = 0;

#[inline(never)]
fn bump() {
    unsafe { T = 7 };
}

#[kani::proof]
fn ok_loop_call_writes_other_static() {
    let ps: *mut i32 = &raw mut S;
    let pt: *mut i32 = &raw mut T;
    let r: &mut i32 = unsafe { &mut *ps };
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &sum, pt)]
    while i < 2 {
        sum = sum.wrapping_add(*r);
        bump();
        i += 1;
    }
    let v: i32 = *r;
    core::hint::black_box((v, sum));
}
