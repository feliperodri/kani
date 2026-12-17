// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `-Z aliasing-footprints` without the aliasing checks checks nothing either.

#[kani::footprint(wr(c))]
#[kani::modifies(c)]
unsafe fn store_two(c: *mut u8) {
    unsafe { *c = 2 };
}

#[kani::proof_for_contract(store_two)]
fn check_store_two() {
    let mut a: u8 = kani::any();
    unsafe { store_two(&raw mut a) };
}
