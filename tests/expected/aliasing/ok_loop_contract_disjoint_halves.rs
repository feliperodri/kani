// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract that swaps elements between the two halves of one array, which
//! `split_at_mut` makes disjoint mutable slices. Both slices are write roots of the loop, in one
//! allocation; each counts only at its own bytes, so the head keeps the other one usable.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ok_loop_contract_disjoint_halves() {
    let mut arr: [u8; 4] = kani::any();
    let (a, b) = arr.split_at_mut(2);
    let n = 2;
    let mut i = 0;
    #[kani::loop_invariant(i <= n)]
    #[kani::loop_modifies(
        &i,
        std::ptr::slice_from_raw_parts_mut(a.as_mut_ptr(), n),
        std::ptr::slice_from_raw_parts_mut(b.as_mut_ptr(), n)
    )]
    while i < n {
        let t = a[i];
        a[i] = b[n - 1 - i];
        b[n - 1 - i] = t;
        i += 1;
    }
    a[0] = 1;
    b[0] = 2;
}
