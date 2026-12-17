// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `reject_modifies_freed_place` with the `modifies` attribute first: the two attributes check each
//! other, whichever expands first.

#[kani::modifies(&raw const b)]
#[kani::footprint(frees(b))]
fn release(b: Box<u8>) {
    drop(b)
}

#[kani::proof]
fn caller() {
    release(Box::new(7u8));
}
