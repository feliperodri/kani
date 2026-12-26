// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A shared reference to a `Cell` carried across iterations, written through in each. Kani cannot
//! check this loop yet: in an execution that follows an older reference to the `Cell` (`m`, from
//! which the carried one derives) in an exposure slot, the loop head relates the carried
//! reference only to the watched and protected slots, so an iteration's access can change that
//! older reference, and the checks fail closed at the end of the iteration. Miri: no undefined
//! behavior.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

use std::cell::Cell;

#[kani::proof]
fn carried_cell() {
    let n: u8 = kani::any();
    let mut c = Cell::new(0u8);
    let cp = &raw mut c;
    let m = unsafe { &mut *cp };
    m.set(1);
    let mut s: &Cell<u8> = &*m;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && core::ptr::eq(s as *const Cell<u8>, cp as *const Cell<u8>))]
    #[kani::loop_modifies(&i, &s, cp)]
    while i < n {
        let t: &Cell<u8> = &*s;
        t.set(i);
        s = t;
        i += 1;
    }
    s.set(7);
    let _v = unsafe { (*cp).get() };
}
