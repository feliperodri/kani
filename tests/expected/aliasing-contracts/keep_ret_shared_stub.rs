// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! A write through the returned pointer is a write to a Frozen tag: the stub reports it in the
//! instance where its keep fills `W`; without the keep's choice of `W`, no instance would watch
//! that tag.

#[kani::footprint(rd(p), returns(keep_shr(p) as Frozen))]
#[kani::ensures(|q: &*mut u8| *q == p)]
unsafe fn share(p: *mut u8) -> *mut u8 {
    let r: &u8 = unsafe { &*p };
    r as *const u8 as *mut u8
}

#[kani::proof_for_contract(share)]
fn check_share() {
    let mut x: u8 = kani::any();
    let _ = unsafe { share(&raw mut x) };
}

#[kani::proof]
#[kani::stub_verified(share)]
fn caller() {
    let mut a = 0u8;
    let q = unsafe { share(&raw mut a) };
    unsafe { *q = 1 };
}
