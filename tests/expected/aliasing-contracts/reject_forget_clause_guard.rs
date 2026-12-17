// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A precondition that names the guard of its own clause bracket, to forget it and leave
//! specification mode on: the macros bind the guard with mixed-site hygiene, which the clause
//! cannot name.

#[kani::requires({ core::mem::forget(__kani_clause_guard); true })]
fn noop() {}

#[kani::proof]
fn caller() {
    noop();
}
