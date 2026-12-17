// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness through_fn_pointer --cbmc-args --object-bits 12

//! The replacement runs inside the function, so a call through a function pointer reaches the stub
//! too, with the tags of its arguments (a call through a function pointer passes them like a direct
//! call of a function of its signature): the stub's read through `p` freezes `a`, and the write
//! through `a` after the call is undefined behavior.

#[kani::footprint(rd(p))]
#[kani::requires(true)]
unsafe fn peek(p: *const u8) -> u8 {
    unsafe { *p }
}

#[kani::proof_for_contract(peek)]
fn check_peek() {
    let a: u8 = kani::any();
    unsafe { peek(&a as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(peek)]
fn through_fn_pointer() {
    let f: unsafe fn(*const u8) -> u8 = peek;
    let mut x = 0u8;
    let p = &raw mut x;
    let a = unsafe { &mut *p };
    *a = 1;
    let _v = unsafe { f(p) };
    *a = 2;
}
