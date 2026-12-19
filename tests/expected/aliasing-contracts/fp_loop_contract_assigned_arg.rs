// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The body assigns its argument in a loop with a contract, so the contract's modifies wrapper
//! captures it through a mutable reference: the loop's roots do not read through such a capture,
//! and the proof fails closed (Miri: no undefined behavior).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(v))]
pub fn walk(mut v: &[u8]) -> usize {
    let mut n = 0;
    #[kani::loop_invariant(n <= 4)]
    while !v.is_empty() && n < 4 {
        v = &v[1..];
        n += 1;
    }
    n
}

#[kani::proof_for_contract(walk)]
fn check_walk() {
    let string: [u8; 4] = kani::any();
    let slice = kani::slice::any_slice_of_array(&string);
    let _ = walk(slice);
}
