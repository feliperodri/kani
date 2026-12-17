// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_share --cbmc-args --object-bits 12

//! The function returns a shared reborrow of its argument as a raw pointer: `keep_shr(p) as
//! Frozen`.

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
