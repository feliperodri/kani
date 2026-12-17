// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_store_through --cbmc-args --object-bits 12

//! The control of `proof_nested_stub_touches`: the inner function's body instead of its stub.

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
fn check_store_through() {
    let mut x: u8 = 0;
    let px = &raw mut x;
    let s = unsafe { &*px };
    unsafe { store_through(px) };
    // The call's write disabled `s`: undefined behavior.
    let _v = *s;
}
