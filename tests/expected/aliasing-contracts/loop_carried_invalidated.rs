// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! Each iteration reassigns the carried reference, then invalidates it: the clause that it is
//! usable where an iteration ends fails as undecided.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn invalidated_in_iteration() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let p = &raw mut x;
    let mut r = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && core::ptr::eq(r as *const u8, p as *const u8))]
    #[kani::loop_modifies(&i, &r, &x)]
    while i < n {
        r = unsafe { &mut *p };
        *r = i;
        unsafe { *p = 9 };
        i += 1;
    }
    *r = 2;
}
