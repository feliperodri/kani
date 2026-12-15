// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract that writes both halves of one array, and a reference to the first
//! element, derived from the first half before the loop and used after it: the loop's write of
//! that element through the half disables the reference, and the write through it after the loop
//! is undefined behavior. The first half's root covers the element, so the head does not keep
//! the reference usable.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ub_loop_contract_half_ref_after() {
    let mut arr: [u8; 4] = kani::any();
    let (a, b) = arr.split_at_mut(2);
    let r: &mut u8 = unsafe { &mut *a.as_mut_ptr() };
    *r = 7;
    let n = 2;
    let mut i = 0;
    #[kani::loop_invariant(i <= n)]
    #[kani::loop_modifies(
        &i,
        std::ptr::slice_from_raw_parts_mut(a.as_mut_ptr(), n),
        std::ptr::slice_from_raw_parts_mut(b.as_mut_ptr(), n)
    )]
    while i < n {
        a[i] = 0;
        b[i] = 0;
        i += 1;
    }
    *r = 5;
}
