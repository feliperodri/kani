// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --harness check_related --cbmc-args --object-bits 12

//! In the ungated mode, the harness reads, after the call, a reference that the call's write
//! disabled: the state after a call that touched the memory is not known (the proof ran from a
//! havoc), so the access fails as undecided, where the harness used to run in specification mode
//! and verify.

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn store(p: *mut u8) {
    unsafe { *p = 1 };
}

#[kani::proof_for_contract(store)]
fn check_unrelated() {
    let mut a: u8 = kani::any();
    unsafe { store(&raw mut a) };
    let mut b = 0u8;
    let pb = &raw mut b;
    let t = unsafe { &*pb };
    unsafe { *pb = 2 };
    let _u = *t;
}

#[kani::proof_for_contract(store)]
fn check_related() {
    let mut a: u8 = kani::any();
    let pa = &raw mut a;
    let s = unsafe { &*pa };
    unsafe { store(pa) };
    let _w = *s;
}

#[kani::proof_for_contract(store)]
fn check_after_fine() {
    let mut a: u8 = kani::any();
    unsafe { store(&raw mut a) };
    let mut b = 0u8;
    let pb = &raw mut b;
    let t = unsafe { &*pb };
    let _u = *t;
    unsafe { *pb = 2 };
}

#[kani::proof_for_contract(store)]
fn check_before() {
    let mut b = 0u8;
    let pb = &raw mut b;
    let t = unsafe { &*pb };
    unsafe { *pb = 2 };
    let _u = *t;
    let mut a: u8 = kani::any();
    unsafe { store(&raw mut a) };
}
