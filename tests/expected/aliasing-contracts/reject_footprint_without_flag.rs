// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A proof of a footprint run with the aliasing checks but without `-Z aliasing-footprints` would
//! verify the function without checking its footprint, which stubs then rely on: the attribute is
//! rejected.

#[kani::footprint(wr(c))]
#[kani::modifies(c)]
unsafe fn store_one(c: *mut u8) {
    unsafe { *c = 1 };
}

#[kani::proof_for_contract(store_one)]
fn check_store_one() {
    let mut a: u8 = kani::any();
    unsafe { store_one(&raw mut a) };
}
