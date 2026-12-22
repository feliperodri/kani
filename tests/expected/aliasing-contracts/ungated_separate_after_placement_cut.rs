// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The precondition cuts the placement where both pointers are equal, so the generated proof does
//! not stand for the placements of its window; the caller passes two separate allocations, which
//! the proof covers with each pointer alone in an allocation that ends where its pointee does:
//! VERIFIED.

// Two different pointers: the precondition cuts the placement where they are equal.
#[kani::requires(p0 != p1)]
#[kani::footprint(rd(p1), wr(p0), wr(p1))]
#[kani::modifies(p0, p1)]
unsafe fn split_write(p0: *mut u8, p1: *mut u8) {
    let r = unsafe { &mut *p1 };
    unsafe { *p0 = 1 };
    *r = 2;
}

#[kani::proof_for_contract(split_write)]
#[kani::pointer_harness(8)]
fn check_split_write() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { split_write(&raw mut a, &raw mut b) };
}

#[kani::proof]
#[kani::stub_verified(split_write)]
fn caller() {
    let mut x = 0u8;
    let mut y = 0u8;
    unsafe { split_write(&raw mut x, &raw mut y) };
}
