// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness write_after_peek --cbmc-args --object-bits 12

//! The stub's read through `p`, the parent of `r`, freezes `r`: the write after the call is
//! undefined behavior. Without a footprint the call fails closed.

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
fn write_after_peek() {
    let mut x = 0u8;
    let p = &raw mut x;
    let r = unsafe { &mut *p };
    *r = 1;
    let _v = unsafe { peek(p) };
    *r = 2;
}
