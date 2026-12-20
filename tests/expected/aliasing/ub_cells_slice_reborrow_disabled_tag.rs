// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reborrow of a slice whose elements hold an `UnsafeCell` next to a plain byte, through
//! a pointer whose tag a write through its parent disabled. The plain bytes are read, which the
//! checks find from the element's layout: creating the reference is undefined behavior.
use std::cell::Cell;

#[kani::proof]
fn ub_cells_slice_reborrow_disabled_tag() {
    let mut a = [(0u8, Cell::new(0u8)), (0u8, Cell::new(0u8))];
    let p = &mut a as *mut [(u8, Cell<u8>); 2];
    let r1 = unsafe { &mut *p };
    let q: *const [(u8, Cell<u8>)] = r1 as *mut [(u8, Cell<u8>); 2] as *const [(u8, Cell<u8>)];
    unsafe { (*p)[0].0 = 1 };
    let r2: &[(u8, Cell<u8>)] = unsafe { &*q };
    let _t = r2 as *const [(u8, Cell<u8>)];
}
