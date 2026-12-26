// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A loop that carries a reference, reassigned to a reborrow of itself in each iteration: the
//! head gives it a tag consistent with the head instead of the unknown tag. Kani cannot check
//! this loop yet: in an execution that follows the reference made before the loop in an exposure
//! slot, the head relates the carried reference only to the watched and protected slots, so an
//! iteration's write can change that older reference, and the checks fail closed at the end of the
//! iteration. Miri: no undefined behavior.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn reborrow_each_iteration() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let p = &raw mut x;
    let mut r = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && core::ptr::eq(r as *const u8, p as *const u8))]
    #[kani::loop_modifies(&i, &r, &x)]
    while i < n {
        let s = &mut *r;
        *s = 1;
        r = s;
        i += 1;
    }
    *r = 2;
    let _v = x;
}
