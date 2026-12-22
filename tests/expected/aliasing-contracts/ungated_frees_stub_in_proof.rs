// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options -Z aliasing-footprints-ungated --cbmc-args --object-bits 12

//! The stub soundness proof's `no_frees`: a stub inside the proof of another footprint has no
//! `frees` item. The gate of a stub inside a footprint proof never passes, in either mode, so the
//! proof of `outer` is GATED, and no ungated result can rely on it.

#[kani::footprint(frees(b))]
fn release(b: Box<u8>) {
    drop(b)
}

#[kani::proof_for_contract(release)]
fn check_release() {
    release(Box::new(kani::any()));
}

#[kani::footprint(frees(b))]
fn outer(b: Box<u8>) {
    release(b)
}

#[kani::proof_for_contract(outer)]
#[kani::stub_verified(release)]
fn check_outer() {
    outer(Box::new(kani::any()));
}
