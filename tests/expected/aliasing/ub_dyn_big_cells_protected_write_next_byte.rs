// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ok_dyn_big_cells_protected_write`: the write is to the byte after the cell, which
//! the protected shared reference to the trait object holds frozen.
use std::cell::Cell;

trait Tr {
    fn last(&self) -> u8;
}

#[repr(C)]
struct Big {
    a: [u8; 64],
    c: Cell<u8>,
    d: u8,
}

impl Tr for Big {
    fn last(&self) -> u8 {
        self.d
    }
}

#[inline(never)]
fn f(raw: *mut u8, t: &dyn Tr) -> u8 {
    unsafe { *raw.add(65) = 1 };
    t.last()
}

#[kani::proof]
fn ub_dyn_big_cells_protected_write_next_byte() {
    let mut big = Big { a: [0; 64], c: Cell::new(0), d: 3 };
    let base = &raw mut big;
    let t: &dyn Tr = unsafe { &*base };
    f(base as *mut u8, t);
}
