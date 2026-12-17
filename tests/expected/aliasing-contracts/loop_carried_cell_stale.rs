// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! The same loop; a write through the owner after it invalidates the carried `Cell` reference,
//! which is then used: undefined behavior.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

use std::cell::Cell;

#[kani::proof]
fn carried_cell_stale() {
    let n: u8 = kani::any();
    let mut c = Cell::new(0u8);
    let p = &raw mut c;
    let m = unsafe { &mut *p };
    m.set(1);
    let mut s: &Cell<u8> = &*m;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && core::ptr::eq(s as *const Cell<u8>, p as *const Cell<u8>))]
    #[kani::loop_modifies(&i, &s, p)]
    while i < n {
        let t: &Cell<u8> = &*s;
        t.set(i);
        s = t;
        i += 1;
    }
    unsafe { (*p).set(3) };
    s.set(7);
}
