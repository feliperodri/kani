// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract calls a function that takes no pointer and writes a static on a path
//! that ends the iteration with `continue`. The write disables a reference created before the
//! loop, which a later iteration reads through.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

#[inline(never)]
fn bump() {
    unsafe { S = 7 };
}

#[kani::proof]
fn ub_loop_continue_call_writes_static() {
    let ps: *mut i32 = &raw mut S;
    let r: &mut i32 = unsafe { &mut *ps };
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 3)]
    #[kani::loop_modifies(&i, &sum, ps)]
    while i < 3 {
        if i == 1 {
            i += 1;
            bump();
            continue;
        }
        sum = sum.wrapping_add(*r);
        i += 1;
    }
    let _ = sum;
}
