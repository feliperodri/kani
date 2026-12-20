// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ub_protected_slice_tail_padding_write`: the write while the reference is protected
//! is to the slice's last element, a cell. Miri (Tree Borrows): no UB.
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

#[inline(never)]
fn write_cell(h: &H, p: *mut u8) -> u32 {
    unsafe { *p.add(6) = 1 };
    h.len
}

#[kani::proof]
fn ok_protected_slice_tail_last_cell_write() {
    let mut buf = [0u32; 2];
    let p = &raw mut buf as *mut u8;
    let h: &H = unsafe { &*h_at(p, 3) };
    std::hint::black_box(write_cell(h, p));
}
