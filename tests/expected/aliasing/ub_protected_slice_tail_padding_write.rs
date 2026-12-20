// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function's shared reference argument to a struct whose tail is a slice of cells is protected
//! while the function runs, the trailing padding after the slice included, which is frozen: a
//! write there through another pointer is undefined behavior. Miri (Tree Borrows): UB, the write
//! at offset 7 is forbidden (a foreign write to a protected frozen byte).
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
fn write_padding(h: &H, p: *mut u8) -> u32 {
    unsafe { *p.add(7) = 1 };
    h.len
}

#[kani::proof]
fn ub_protected_slice_tail_padding_write() {
    let mut buf = [0u32; 2];
    let p = &raw mut buf as *mut u8;
    let h: &H = unsafe { &*h_at(p, 3) };
    std::hint::black_box(write_padding(h, p));
}
