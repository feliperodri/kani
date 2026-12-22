// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of the proofs whose pointees are empty: a slice argument that is the whole of the
//! harness's array, alone and tight in every execution; the caller verifies. Miri: no undefined
//! behavior.

#[cfg_attr(kani, kani::footprint(rd(s)))]
fn first(s: &[u8]) -> u8 {
    if s.is_empty() { 0 } else { s[0] }
}

#[cfg(kani)]
#[kani::proof_for_contract(first)]
#[kani::pointer_harness(4)]
fn check_first() {
    let arr: [u8; 2] = kani::any();
    let _ = first(&arr);
}

fn caller_body() {
    let arr = [7u8; 2];
    let _ = first(&arr);
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(first)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
