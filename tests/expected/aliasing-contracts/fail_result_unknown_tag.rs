// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! As `fail_result_without_keep`: the access through the stub's result fails as undecided, as it
//! would in a later version that may lift the gate of this footprint, which has no keeps.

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
