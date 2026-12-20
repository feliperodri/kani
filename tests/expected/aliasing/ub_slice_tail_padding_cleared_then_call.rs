// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A raw pointer clears every byte after the header of a struct whose tail is a slice of cells,
//! the cells and the trailing padding after them; passing the shared reference to a function then
//! retags it, which reads the frozen padding through the disabled tag. Miri (Tree Borrows): UB at
//! offset 7, the function's entry retag.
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
fn header(h: &H) -> u32 {
    h.len
}

#[kani::proof]
fn ub_slice_tail_padding_cleared_then_call() {
    let mut buf = [0u32; 2];
    let p = &raw mut buf as *mut u8;
    let h: &H = unsafe { &*h_at(p, 3) };
    unsafe { std::ptr::write_bytes(p.add(4), 0, std::mem::size_of_val(h) - 4) };
    std::hint::black_box(header(h));
}
