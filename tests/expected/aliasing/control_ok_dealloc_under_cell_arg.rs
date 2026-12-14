// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control (Miri accepts): memory is deallocated while a protected `&Cell` argument points to it.
//! Miri does not check `Cell` permissions for protectors at deallocation.

use std::cell::Cell;

fn free(c: &Cell<u32>, b: *mut Cell<u32>) {
    c.set(3);
    let _ = c as *const Cell<u32> as usize;
    unsafe { drop(Box::from_raw(b)) };
}

#[kani::proof]
fn control_ok_dealloc_under_cell_arg() {
    let b = Box::into_raw(Box::new(Cell::new(1u32)));
    let c: &Cell<u32> = unsafe { &*b };
    free(c, b);
}
