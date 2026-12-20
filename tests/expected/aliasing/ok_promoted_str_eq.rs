// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Comparing a string with a literal passes a reference to a promoted constant that holds the
//! literal's reference: the comparison reads that reference from the constant's memory, where it
//! has the root tag of the literal's allocation.
#[inline(never)]
fn is_abc(s: &str) -> bool {
    s == "abc"
}

#[kani::proof]
fn ok_promoted_str_eq() {
    assert!(is_abc("abc"));
    assert!(!is_abc("abd"));
}
