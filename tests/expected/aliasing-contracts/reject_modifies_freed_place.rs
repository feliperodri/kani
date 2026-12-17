// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `modifies(&b)` with `frees(b)`: the stub's havoc would put another `Box` in `b`'s place, while
//! the footprint frees the caller's, which the havoc would replace. Rejected.

#[kani::footprint(frees(b))]
#[kani::modifies(&b)]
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
