// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! The call's write to the static disables the caller's reference into it.

static mut G: u8 = 0;

#[kani::footprint(wr(static G))]
#[kani::modifies(&raw mut G)]
fn set_g() {
    unsafe { G = 1 }
}

#[kani::proof_for_contract(set_g)]
fn check_set_g() {
    let r = unsafe { &mut *(&raw mut G) };
    *r = 5;
    set_g();
}

#[kani::proof]
#[kani::stub_verified(set_g)]
fn caller() {
    let r = unsafe { &mut *(&raw mut G) };
    *r = 5;
    set_g();
    *r = 6;
}
