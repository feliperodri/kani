// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A loop with a contract that accesses no memory, in a function whose footprint the harness
//! proves. The head of such a loop lets an unprotected slot become initialized whatever the loop
//! accesses, which no result depends on: the end check compares initialization only for protected
//! nodes, and the proof verifies.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(v))]
pub fn count(v: &[u8]) -> usize {
    let mut index = 0;
    let len = v.len();
    #[kani::loop_invariant(index <= len)]
    while index < len {
        index += 1;
    }
    index
}

#[kani::proof_for_contract(count)]
fn check_count() {
    let string: [u8; 4] = kani::any();
    let slice = kani::slice::any_slice_of_array(&string);
    let _ = count(slice);
}
