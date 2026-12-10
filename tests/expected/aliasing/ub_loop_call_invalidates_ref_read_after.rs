// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract never uses a reference created before it, but calls a function that
//! takes no pointer and writes the static the reference points to. The write disables the
//! reference, so reading through it after the loop is undefined behavior: the state after the
//! loop, which comes from the loop head, must not keep the reference valid.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

#[inline(never)]
fn bump() {
    unsafe { S = 7 };
}

#[kani::proof]
fn ub_loop_call_invalidates_ref_read_after() {
    let ps: *mut i32 = &raw mut S;
    let r: &mut i32 = unsafe { &mut *ps };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 1)]
    #[kani::loop_modifies(&i, ps)]
    while i < 1 {
        bump();
        i += 1;
    }
    let v: i32 = *r;
    core::hint::black_box(v);
}
