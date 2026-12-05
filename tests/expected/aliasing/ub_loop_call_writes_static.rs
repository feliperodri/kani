// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract calls a function that takes no pointer but writes a static, which a
//! reference created before the loop points to. The write disables the reference, and the next
//! iteration reads through it, so the state at the loop head must not keep it valid.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

#[inline(never)]
fn bump() {
    unsafe { S = 7 };
}

#[kani::proof]
fn ub_loop_call_writes_static() {
    let ps: *mut i32 = &raw mut S;
    let r: &mut i32 = unsafe { &mut *ps };
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &sum, ps)]
    while i < 2 {
        sum = sum.wrapping_add(*r);
        bump();
        i += 1;
    }
}
