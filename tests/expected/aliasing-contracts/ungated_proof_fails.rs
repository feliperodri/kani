// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The footprint leaves out the write, and its proof fails: the stub's harness has no failure of
//! its own, and still fails, since the proof it relies on did not verify.

#[kani::footprint(rd(q))]
#[kani::modifies(c)]
unsafe fn store_wrong(c: *mut u8, q: *const u8) -> u8 {
    unsafe { *c = 1 };
    unsafe { *q }
}

#[kani::proof_for_contract(store_wrong)]
fn check_store_wrong() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { store_wrong(&raw mut a, &b as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(store_wrong)]
fn separate_call() {
    let mut x = 0u8;
    let y = 5u8;
    let _v = unsafe { store_wrong(&raw mut x, &y as *const u8) };
}
