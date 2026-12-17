// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness int_argument --cbmc-args --object-bits 12

//! A stub fails closed on a pointer from an integer: it was proved for the allocation's own tree.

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
fn int_argument() {
    let mut x = 0u8;
    let addr = (&raw mut x).expose_provenance();
    let p = core::ptr::with_exposed_provenance_mut::<u8>(addr);
    unsafe { set_raw(p) };
}
