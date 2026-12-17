// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_store_through --cbmc-args --object-bits 12

//! A footprint stub inside the call of a proof's target writes the tracked byte through a raw
//! pointer: its event touches the byte, so the harness's state there is not restored after the
//! call, and the harness's read of `s` fails as undecided, as with the body
//! (`proof_nested_stub_touches_inlined`). Before, the stub's events did not touch the byte, and the
//! read was checked against the harness's state from before the call, where `s` is still valid.

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn store_one(p: *mut u8) {
    unsafe { *p = 1 };
}

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn store_through(p: *mut u8) {
    unsafe { store_one(p) };
}

#[kani::proof_for_contract(store_one)]
fn check_store_one() {
    let mut x: u8 = kani::any();
    unsafe { store_one(&raw mut x) };
}

#[kani::proof_for_contract(store_through)]
#[kani::stub_verified(store_one)]
fn check_store_through() {
    let mut x: u8 = 0;
    let px = &raw mut x;
    let s = unsafe { &*px };
    unsafe { store_through(px) };
    // The call's write disabled `s`: undefined behavior.
    let _v = *s;
}
