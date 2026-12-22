// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The slice of the proof's call is the first byte of a two-byte array, so no call of the proof
//! had an allocation that ends where the slice does, and a caller's allocation may: GATED, though
//! this caller is fine (Miri: no undefined behavior; the precision that the extent check costs).

#[kani::requires(!s.is_empty())]
#[kani::footprint(rd(s))]
fn head(s: &[u8]) -> u8 {
    s[0]
}

#[kani::proof_for_contract(head)]
#[kani::pointer_harness(2)]
fn check_head() {
    let b: [u8; 2] = kani::any();
    let _ = head(&b[..1]);
}

#[kani::proof]
#[kani::stub_verified(head)]
fn caller() {
    let bytes = [7u8];
    let _v = head(&bytes);
}
