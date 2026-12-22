// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options -Z aliasing-footprints-ungated --cbmc-args --object-bits 12

//! The ungated mode's exclusion list: a static source, which the stub soundness proof does not
//! have: the stub stays GATED in the ungated mode.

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
    set_g();
    let r = unsafe { &mut *(&raw mut G) };
    *r = 6;
}
