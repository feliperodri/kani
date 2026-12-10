// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Three functions and a manual harness for each. The test's fake goto-instrument (or goto-cc)
//! fails only for the models that contain `fails_in_goto_instrument`; with the real tools every
//! harness verifies.

pub fn verified_before(x: u8) -> u8 {
    x / 2
}

pub fn fails_in_goto_instrument(x: u8) -> u8 {
    x / 4
}

pub fn verified_after(x: u8) -> u8 {
    x / 3
}

#[kani::proof]
fn check_before() {
    let x: u8 = kani::any();
    assert!(verified_before(x) <= 127);
}

#[kani::proof]
fn check_marker() {
    let x: u8 = kani::any();
    assert!(fails_in_goto_instrument(x) <= 63);
}

#[kani::proof]
fn check_after() {
    let x: u8 = kani::any();
    assert!(verified_after(x) <= 85);
}
