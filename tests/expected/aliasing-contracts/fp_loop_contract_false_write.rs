// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A false footprint next to a loop with a contract: the loop writes through `v`, and the footprint
//! only reads it. The proof fails its footprint check (Miri: no undefined behavior; the footprint
//! omits the writes).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(v))]
#[kani::modifies(v)]
pub fn zero(v: &mut [u8]) -> usize {
    let mut index = 0;
    let len = v.len();
    #[kani::loop_invariant(index <= len)]
    while index < len {
        v[index] = 0;
        index += 1;
    }
    index
}

#[kani::proof_for_contract(zero)]
fn check_zero() {
    let mut string: [u8; 4] = kani::any();
    let slice = kani::slice::any_slice_of_array_mut(&mut string);
    let _ = zero(slice);
}
