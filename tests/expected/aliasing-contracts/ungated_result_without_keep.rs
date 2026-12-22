// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options -Z aliasing-footprints-ungated --harness caller --cbmc-args --object-bits 12

//! The same in the ungated mode, where the footprint (no keeps) is ungated: the access still fails
//! as undecided.

#[kani::footprint()]
#[kani::ensures(|q: &*mut u8| *q == p)]
fn pass_through(p: *mut u8) -> *mut u8 {
    p
}

#[kani::proof_for_contract(pass_through)]
fn check_pass_through() {
    let mut x: u8 = kani::any();
    let _ = pass_through(&raw mut x);
}

#[kani::proof]
#[kani::stub_verified(pass_through)]
fn caller() {
    let mut x = 0u8;
    let q = pass_through(&raw mut x);
    unsafe { *q = 1 };
}
