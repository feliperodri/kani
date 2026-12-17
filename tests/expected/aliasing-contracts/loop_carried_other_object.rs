// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A carried reference that alternates between two locals.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn alternating_objects() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let mut y = 0u8;
    let px = &raw mut x;
    let py = &raw mut y;
    let mut cur: &mut u8 = unsafe { &mut *px };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && (core::ptr::eq(cur as *const u8, px as *const u8) || core::ptr::eq(cur as *const u8, py as *const u8)))]
    #[kani::loop_modifies(&i, &cur, &x, &y)]
    while i < n {
        cur = if i % 2 == 0 { unsafe { &mut *py } } else { unsafe { &mut *px } };
        *cur = i;
        i += 1;
    }
    *cur = 9;
}
