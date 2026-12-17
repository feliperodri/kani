// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A raw pointer carried across iterations is the root pointer where the loop starts and a
//! copy of an active `&mut` after an iteration. The read through the root freezes the `&mut`.
//! The loop's roots come from the tags where the loop starts, so every head allows the freeze;
//! roots evaluated with each head's own tags would make the next head, whose roots are all below
//! the `&mut`, assume it is still active. The write after the loop is undefined behavior once
//! the loop ran.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn carried_root_moves_below_write() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let p = &raw mut x;
    let w = unsafe { &mut *p };
    *w = 1;
    let mut s: *const u8 = p;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && core::ptr::eq(s, p as *const u8))]
    #[kani::loop_modifies(&i, &s)]
    while i < n {
        let _v = unsafe { *s };
        s = w as *const u8;
        i += 1;
    }
    *w = 2;
}
