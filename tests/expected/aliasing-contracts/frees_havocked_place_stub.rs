// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! A `modifies` target that names `b`'s place through a call, which the macros cannot see: the
//! stub's havoc puts another `Box` in `b`, and the stub frees the one it saved before, the
//! caller's, so the caller's read through its raw pointer is a use after free, as with the body
//! (freeing the havoc's `Box` instead would hide it).

#[kani::footprint(frees(b))]
#[kani::modifies(core::convert::identity(&b))]
fn release(b: Box<u8>) {
    drop(b)
}

#[kani::proof_for_contract(release)]
fn check_release() {
    release(Box::new(kani::any()));
}

#[kani::proof]
#[kani::stub_verified(release)]
fn caller() {
    let raw = Box::into_raw(Box::new(7u8));
    release(unsafe { Box::from_raw(raw) });
    let _v = unsafe { *raw };
}
