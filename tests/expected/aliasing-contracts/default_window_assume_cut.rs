// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `ungated_assume_cuts_placement` in the default mode. An assumption in the body cuts every
//! execution where the two pointers are equal, one of the placements of the window; the caller
//! passes one pointer twice (Miri, without the assumption: UB, "write access ... is forbidden").
//! The default mode lifts no gate, and its gate stands for every condition that the ungated mode
//! checks before it lifts one, the placement covers among them: the caller is GATED, a failure.
//! The ungated mode, where a gate can lift, applies the covers of the window's placements.

#[kani::footprint(rd(p1), wr(p0), wr(p1))]
#[kani::modifies(p0, p1)]
unsafe fn split_write(p0: *mut u8, p1: *mut u8) {
    // Kani runs no execution with both pointers equal past this point.
    kani::assume(p0 != p1);
    let r = unsafe { &mut *p1 };
    unsafe { *p0 = 1 };
    *r = 2;
}

#[kani::proof_for_contract(split_write)]
#[kani::pointer_harness(8)]
fn check_split_write() {
    let mut a: [u8; 32] = kani::any();
    let mut b: u8 = kani::any();
    unsafe { split_write(a.as_mut_ptr(), &raw mut b) };
}

#[kani::proof]
#[kani::stub_verified(split_write)]
fn caller() {
    let mut a = [0u8; 32];
    let p = a.as_mut_ptr();
    unsafe { split_write(p, p) };
}
