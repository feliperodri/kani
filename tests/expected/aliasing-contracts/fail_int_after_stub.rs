// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness int_after --cbmc-args --object-bits 12

//! After a stub, a pointer from an integer fails closed: the exposure state is not the body's.

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn set_raw(p: *mut u8) {
    unsafe { *p = 1 };
}

#[kani::proof_for_contract(set_raw)]
fn check_set_raw() {
    let mut x: u8 = kani::any();
    unsafe { set_raw(&raw mut x) };
}

#[kani::proof]
#[kani::stub_verified(set_raw)]
fn int_after() {
    let mut x = 0u8;
    let p = &raw mut x;
    let addr = p.expose_provenance();
    unsafe { set_raw(p) };
    let q = core::ptr::with_exposed_provenance_mut::<u8>(addr);
    unsafe { *q = 2 };
}
