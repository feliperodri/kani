// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The first call of `make` allocates an object and touches no other memory; the second call fails
//! as undecided at its start where the tracked byte is in that object. After it, the write through
//! `p` disables `r`, and the read through `r` is undefined behavior.

#[kani::footprint()]
fn make() -> *mut u8 {
    Box::into_raw(Box::new(7u8))
}

#[kani::proof_for_contract(make)]
fn check_make() {
    let p = make();
    let _q = make();
    let r: &u8 = unsafe { &*p };
    unsafe { *p = 1 };
    let _v = *r;
}
