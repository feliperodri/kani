// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract that writes through a reference at an index given by a parameter which
//! the function sets to a constant only after the loop: the index is the caller's value in the
//! loop, so the reference's root counts for its whole pointee, not for the element at the
//! constant, and the loop verifies.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn fill(x: &mut [u8; 4], mut i: usize) -> usize {
    let mut k: u8 = 0;
    #[kani::loop_invariant(k <= 3)]
    while k < 3 {
        x[i] = k;
        k += 1;
    }
    i = 0;
    i
}

#[kani::proof]
fn ok_loop_contract_root_index_argument_reassigned() {
    let mut a = [0u8; 4];
    let i = fill(&mut a, 2);
    assert!(i == 0);
}
