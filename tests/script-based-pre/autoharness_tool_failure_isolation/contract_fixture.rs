// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Two functions with contracts, a contract harness for each and a plain harness. The test's fake
//! goto-instrument fails on the contract instrumentation (`--dfcc`) of `check_dfcc_fails` only;
//! with the real tools every harness verifies.
//!
//! Kani runs the harnesses of one file from the last one in the file to the first, so
//! `check_dfcc_fails`, the last one here, runs first and the two other harnesses start after its
//! failure. Keep it last.

#[kani::requires(x < 200)]
#[kani::ensures(|r| *r == x + 1)]
pub fn dfcc_fails(x: u8) -> u8 {
    x + 1
}

#[kani::requires(x > 0)]
#[kani::ensures(|r| *r < x)]
pub fn halve(x: u8) -> u8 {
    x / 2
}

#[kani::proof_for_contract(halve)]
fn check_halve() {
    let x: u8 = kani::any();
    halve(x);
}

#[kani::proof]
fn check_plain() {
    let x: u8 = kani::any();
    assert!(x / 5 <= 51);
}

#[kani::proof_for_contract(dfcc_fails)]
fn check_dfcc_fails() {
    let x: u8 = kani::any();
    dfcc_fails(x);
}
