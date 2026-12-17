// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_store_one --cbmc-args --object-bits 12

//! In a footprint proof's harness, after the call touched the tracked byte, a stub's read there
//! fails as undecided like any access, instead of being decided against the proof's state, which
//! does not describe the harness after the call.

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn store_one(p: *mut u8) {
    unsafe { *p = 1 };
}

#[kani::footprint(rd(s))]
unsafe fn peek(s: *const u8) -> u8 {
    unsafe { *s }
}

#[kani::proof_for_contract(peek)]
fn check_peek() {
    let x: u8 = kani::any();
    let _ = unsafe { peek(&raw const x) };
}

#[kani::proof_for_contract(store_one)]
#[kani::stub_verified(peek)]
fn check_store_one() {
    let mut x: u8 = 0;
    let px = &raw mut x;
    let s = unsafe { &*px };
    unsafe { store_one(px) };
    // A stub's read through a pointer from `s`, which the call's write disabled.
    let _v = unsafe { peek(s as *const u8) };
}
