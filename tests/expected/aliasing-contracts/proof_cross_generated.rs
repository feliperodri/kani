// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The generated pointer harness builds the aliased placement, where the body is undefined
//! behavior: the proof fails.

#[kani::footprint(rd(p1), wr(p0), wr(p1))]
#[kani::modifies(p0, p1)]
unsafe fn cross(p0: *mut u8, p1: *mut u8) {
    let b = unsafe { &mut *p1 };
    unsafe { *p0 = 1 };
    *b = 2;
}

#[kani::proof_for_contract(cross)]
#[kani::pointer_harness(1)]
fn check_cross() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { cross(&raw mut a, &raw mut b) };
}
