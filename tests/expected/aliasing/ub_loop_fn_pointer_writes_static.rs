// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! As `ub_loop_call_writes_static`, through a function pointer: the compiler does not know the
//! callee.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

#[inline(never)]
fn bump() {
    unsafe { S = 7 };
}

#[kani::proof]
fn ub_loop_fn_pointer_writes_static() {
    let f: fn() = if kani::any() { bump } else { bump };
    let ps: *mut i32 = &raw mut S;
    let r: &mut i32 = unsafe { &mut *ps };
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &sum, ps)]
    while i < 2 {
        sum = sum.wrapping_add(*r);
        f();
        i += 1;
    }
}
