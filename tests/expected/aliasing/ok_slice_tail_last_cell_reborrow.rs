// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ub_slice_tail_padding_reborrow`: the write through the other pointer is to the
//! slice's last element, a cell, so the shared reference stays usable and the reborrow is fine.
//! Miri (Tree Borrows): no UB.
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
fn ok_slice_tail_last_cell_reborrow() {
    let mut buf = [0u32; 2];
    let p = &raw mut buf as *mut u8;
    let h: &H = unsafe { &*h_at(p, 3) };
    unsafe { *p.add(6) = 1 };
    let h2: &H = &*h;
    assert!(h2.data[2].get() == 1);
    std::hint::black_box(h2.len);
}
