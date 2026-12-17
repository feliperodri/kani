// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z unstable-options --cbmc-args --object-bits 12

//! `#[kani::recursion]` on a function with a value contract and no footprint, with footprints
//! on: the contract's machinery accesses its tracker as memory of the program, as without
//! footprints. The proof's inner call is a replacement by the value contract, which the checks
//! cannot check without a footprint, with or without `-Z aliasing-footprints`.

#[kani::requires(n <= 3)]
#[kani::ensures(|r: &u8| *r == n)]
#[kani::recursion]
fn count(n: u8) -> u8 {
    if n == 0 { 0 } else { 1 + count(n - 1) }
}

#[kani::proof_for_contract(count)]
fn check_count() {
    let n: u8 = kani::any();
    let _ = count(n);
}
