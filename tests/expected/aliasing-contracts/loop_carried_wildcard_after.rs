// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! After a head that gave a carried pointer a tag, an access through a pointer created from an
//! integer cannot be checked: the head freed the slots that would decide it.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn wildcard_after_loop() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let p = &raw mut x;
    let mut r = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3 && i <= n && core::ptr::eq(r as *const u8, p as *const u8))]
    #[kani::loop_modifies(&i, &r, &x)]
    while i < n && i < 3 {
        let s = &mut *r;
        *s = 1;
        r = s;
        i += 1;
    }
    *r = 2;
    let a = p.expose_provenance();
    let q = core::ptr::with_exposed_provenance_mut::<u8>(a);
    unsafe { *q = 3 };
}
