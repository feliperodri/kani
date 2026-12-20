// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ok_cell_past_64_protected_write`: the write is to the byte after the cell, which
//! the protected shared reference holds frozen.
use std::cell::Cell;

#[repr(C)]
struct Big {
    a: [u8; 64],
    c: Cell<u8>,
    d: u8,
}

#[inline(never)]
fn f(raw: *mut u8, b: &Big) -> u8 {
    unsafe { *raw.add(65) = 1 };
    b.c.get()
}

#[kani::proof]
fn ub_cell_past_64_protected_write_next_byte() {
    let mut big = Big { a: [0; 64], c: Cell::new(0), d: 0 };
    let base = &raw mut big;
    let b = unsafe { &*base };
    f(base as *mut u8, b);
}
