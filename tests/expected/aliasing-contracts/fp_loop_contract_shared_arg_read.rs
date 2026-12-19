// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A body that reads through two shared-reference arguments, with the footprint `rd(a)`: a read
//! through a reference argument is covered by its entry retag, which already reads the pointee
//! under the argument's protector, so a later read through it changes no borrow state. The proof
//! verifies with a loop with a contract as without one (Miri: no undefined behavior).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(a))]
pub fn both_loop(a: &u8, b: &u8) -> u8 {
    let mut acc = 0u8;
    let mut i = 0u8;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        acc ^= *a ^ *b;
        i += 1;
    }
    acc
}

#[kani::footprint(rd(a))]
pub fn both(a: &u8, b: &u8) -> u8 {
    *a ^ *b
}

#[kani::proof_for_contract(both_loop)]
fn check_both_loop() {
    let x: u8 = kani::any();
    let y: u8 = kani::any();
    let _ = both_loop(&x, &y);
}

#[kani::proof_for_contract(both)]
fn check_both() {
    let x: u8 = kani::any();
    let y: u8 = kani::any();
    let _ = both(&x, &y);
}
