// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared slice of `(u8, Cell<u8>)`-shaped elements: a write through another pointer to the cell
//! of the second element leaves the slice usable.
use std::cell::Cell;

#[repr(C)]
struct T2 {
    a: u8,
    c: Cell<u8>,
}

#[kani::proof]
fn ok_slice_cells_stride_2_foreign_write() {
    let mut v = [T2 { a: 0, c: Cell::new(0) }, T2 { a: 0, c: Cell::new(0) }];
    let p = &raw mut v;
    let s: &[T2] = unsafe { &*(p as *const [T2]) };
    unsafe { *(p as *mut u8).add(3) = 1 };
    assert!(s[1].c.get() == 1);
    assert!(s[1].a == 0);
}
