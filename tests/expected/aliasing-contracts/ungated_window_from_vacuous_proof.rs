// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The caller's two pointers into one object need the generated proof's window, but that proof
//! never reaches its call (it fails as vacuous), while the other proof returns with separate
//! arguments. A placement in the window now needs a generated proof of the window's size that
//! verified and returned from a call of the instantiation: GATED.

#[kani::footprint(rd(q))]
#[kani::modifies(c)]
unsafe fn copy_if_same(c: *mut u8, q: *const u8) -> u8 {
    let v = unsafe { *q };
    if core::ptr::eq(c as *const u8, q) {
        unsafe { *c = v.wrapping_add(1) };
    }
    v
}

#[kani::proof_for_contract(copy_if_same)]
#[kani::pointer_harness(2)]
fn check_generated() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    // No execution reaches the call.
    kani::assume(a < b && b < a);
    let _ = unsafe { copy_if_same(&raw mut a, &b) };
}

#[kani::proof_for_contract(copy_if_same)]
fn check_separate() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let _ = unsafe { copy_if_same(&raw mut a, &b) };
}

#[kani::proof]
#[kani::stub_verified(copy_if_same)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _v = unsafe { copy_if_same(px, px) };
    let _w = *s;
}
