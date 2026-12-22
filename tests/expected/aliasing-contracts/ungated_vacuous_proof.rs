// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The proof's harness never reaches the call, so the wrong footprint (it leaves out the write
//! through `c`) is not checked: the proof fails as vacuous, since no execution reaches the contract
//! check. Every footprint proof also covers a return from the call, and the ungated mode counts the
//! proof only if it verified and that cover is satisfied.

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
    // No execution reaches the call.
    kani::assume(a < b && b < a);
    unsafe { store_wrong(&raw mut a, &b as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(store_wrong)]
fn caller() {
    let mut x = 0u8;
    let y = 5u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _v = unsafe { store_wrong(px, &y as *const u8) };
    let _w = *s;
}
