// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! A stub generates its raw pointer result as any pointer, whose tag the aliasing checks do not
//! know unless a `returns` item gives it one: the access through it fails as undecided.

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
