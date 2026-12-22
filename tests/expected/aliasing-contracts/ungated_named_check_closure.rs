// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! `proof_named_check_closure` with a generated proof and a caller that relies on the stub: the
//! proof reports the undefined behavior, so the ungated mode does not count it and the caller is
//! GATED.

#[kani::footprint(rd(p), wr(p))]
#[kani::modifies(p)]
unsafe fn poke(p: *mut u8) {
    let __kani_check_poke = move |r: &mut u8| {
        *r = 1;
        unsafe { *p = 5 };
    };
    __kani_check_poke(unsafe { &mut *p });
}

#[kani::proof_for_contract(poke)]
#[kani::pointer_harness(1)]
fn check_poke() {
    let mut x: u8 = kani::any();
    unsafe { poke(&raw mut x) };
}

#[kani::proof]
#[kani::stub_verified(poke)]
fn caller() {
    let mut x: u8 = 0;
    unsafe { poke(&raw mut x) };
}
