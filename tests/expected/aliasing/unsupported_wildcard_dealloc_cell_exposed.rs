// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control (Miri accepts): a Box is deallocated through a pointer created from an integer whose
//! exposed tag is a `Cell` made from the Box.

use std::cell::Cell;

#[kani::proof]
fn unsupported_wildcard_dealloc_cell_exposed() {
    let b = Box::into_raw(Box::new(Cell::new(1u32)));
    let c: &Cell<u32> = unsafe { &*b };
    c.set(2);
    let p = c as *const Cell<u32> as usize as *mut Cell<u32>;
    unsafe { drop(Box::from_raw(p)) };
}
