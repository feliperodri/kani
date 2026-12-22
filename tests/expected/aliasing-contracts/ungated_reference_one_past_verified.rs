// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The function computes the pointer one past its reference's pointee, which every allocation
//! that holds the pointee allows. The proof's reference is to a lone byte: VERIFIED, and so is a
//! caller with a lone byte (Miri: no undefined behavior).

#[kani::footprint(rd(r))]
unsafe fn first(r: &u8) -> u8 {
    let p = r as *const u8;
    let _q = unsafe { p.add(1) };
    *r
}

#[kani::proof_for_contract(first)]
#[kani::pointer_harness(2)]
fn check_first() {
    let b: u8 = kani::any();
    let _ = unsafe { first(&b) };
}

#[kani::proof]
#[kani::stub_verified(first)]
fn caller() {
    let x = 7u8;
    let _v = unsafe { first(&x) };
}
