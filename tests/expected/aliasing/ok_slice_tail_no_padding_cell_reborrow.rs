// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A struct whose tail is a slice of cells, with four elements: the value has no trailing padding
//! and its last byte is a cell, so a write there through another pointer leaves the shared
//! reference usable. Miri (Tree Borrows): no UB.
use std::cell::Cell;

#[repr(C)]
struct H {
    len: u32,
    data: [Cell<u8>],
}

/// `n` elements of `H` over the buffer at `p`.
fn h_at(p: *mut u8, n: usize) -> *const H {
    std::ptr::slice_from_raw_parts_mut(p, n) as *const H
}

#[kani::proof]
fn ok_slice_tail_no_padding_cell_reborrow() {
    let mut buf = [0u32; 2];
    let p = &raw mut buf as *mut u8;
    let h: &H = unsafe { &*h_at(p, 4) };
    assert!(std::mem::size_of_val(h) == 8);
    unsafe { *p.add(7) = 1 };
    let h2: &H = &*h;
    assert!(h2.data[3].get() == 1);
    std::hint::black_box(h2.len);
}
