// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A recursive function with a value contract and no footprint, with footprints on, whose
//! precondition never reaches the recursive call: the proof verifies.

#[kani::requires(n <= 1)]
#[kani::ensures(|r: &u8| *r == n)]
fn count(n: u8) -> u8 {
    if n < 2 { n } else { 1 + count(n - 1) }
}

#[kani::proof_for_contract(count)]
fn check_count() {
    let n: u8 = kani::any();
    let _ = count(n);
}
