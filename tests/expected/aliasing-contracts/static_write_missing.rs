// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_set_g --cbmc-args --object-bits 12

//! Without it, the instance where `W` holds the caller's reference into the static sees the body's
//! write disable it, and the empty footprint leave it Active.

static mut G: u8 = 0;

#[kani::footprint()]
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
