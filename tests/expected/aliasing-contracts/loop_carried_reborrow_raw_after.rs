// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! The same loop; a write through the raw pointer after it invalidates the carried reference,
//! which is then used: undefined behavior.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn raw_write_after_loop() {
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
    unsafe { *p = 5 };
    *r = 2;
}
