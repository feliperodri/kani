// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ok_slice_cells_stride_3_foreign_write`: the write through the other pointer is to
//! the byte after that cell, which the shared slice holds frozen.
use std::cell::Cell;

#[repr(C)]
struct T3 {
    a: u8,
    c: Cell<u8>,
    b: u8,
}

#[kani::proof]
fn ub_slice_cells_stride_3_foreign_write() {
    let mut v = [T3 { a: 0, c: Cell::new(0), b: 0 }, T3 { a: 0, c: Cell::new(0), b: 0 }];
    let p = &raw mut v;
    let s: &[T3] = unsafe { &*(p as *const [T3]) };
    unsafe { *(p as *mut u8).add(5) = 1 };
    assert!(s[1].b == 1);
}
