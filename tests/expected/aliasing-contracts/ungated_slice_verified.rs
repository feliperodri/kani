// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A slice argument, alone in the caller's array. The proof's call gives the slice an allocation
//! that ends where the slice does, so a caller's allocation, which holds the slice, starts no
//! later and ends no earlier: VERIFIED (Miri: no undefined behavior).

#[kani::requires(!s.is_empty())]
#[kani::footprint(rd(s))]
fn head(s: &[u8]) -> u8 {
    s[0]
}

#[kani::proof_for_contract(head)]
#[kani::pointer_harness(2)]
fn check_head() {
    let b: [u8; 2] = kani::any();
    let _ = head(&b);
}

#[kani::proof]
#[kani::stub_verified(head)]
fn caller() {
    let bytes = [7u8, 8u8];
    let _v = head(&bytes);
}
