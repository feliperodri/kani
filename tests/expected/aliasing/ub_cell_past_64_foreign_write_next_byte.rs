// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ok_cell_past_64_foreign_write`: the write through the other pointer is to the byte
//! after the cell, which the shared reference holds frozen, so the later read through the
//! reference is undefined behavior.
use std::cell::Cell;

#[repr(C)]
struct Big {
    a: [u8; 64],
    c: Cell<u8>,
    d: u8,
}

#[kani::proof]
fn ub_cell_past_64_foreign_write_next_byte() {
    let mut x = Big { a: [0; 64], c: Cell::new(0), d: 0 };
    let p = &raw mut x;
    let r: &Big = unsafe { &*p };
    unsafe { *(p as *mut u8).add(65) = 1 };
    assert!(r.d == 1);
}
