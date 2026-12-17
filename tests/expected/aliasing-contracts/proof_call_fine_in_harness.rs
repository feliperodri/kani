// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The control: the harness's call through a pointer it may use verifies.

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn store(p: *mut u8) {
    unsafe { *p = 1 };
}

#[kani::proof_for_contract(store)]
fn check_store() {
    let mut x: u8 = 0;
    let first = &mut x;
    *first = 5;
    let p = first as *mut u8;
    unsafe { store(p) };
}
