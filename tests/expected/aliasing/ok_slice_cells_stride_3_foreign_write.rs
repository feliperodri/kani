// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared slice of elements three bytes long with a `Cell` in the middle: a write through
//! another pointer to the cell of the last element leaves the slice usable.
use std::cell::Cell;

#[repr(C)]
struct T3 {
    a: u8,
    c: Cell<u8>,
    b: u8,
}

#[kani::proof]
fn ok_slice_cells_stride_3_foreign_write() {
    let mut v = [T3 { a: 0, c: Cell::new(0), b: 0 }, T3 { a: 0, c: Cell::new(0), b: 0 }];
    let p = &raw mut v;
    let s: &[T3] = unsafe { &*(p as *const [T3]) };
    unsafe { *(p as *mut u8).add(4) = 1 };
    assert!(s[1].c.get() == 1);
    assert!(s[1].b == 0);
}
