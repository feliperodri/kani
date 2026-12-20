// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function gets a shared reference to a trait object whose value has its `Cell` past its first
//! 64 bytes, and writes the cell's byte through a raw pointer while the reference is protected: a
//! cell's bytes allow it.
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
    unsafe { *raw.add(64) = 1 };
    t.last()
}

#[kani::proof]
fn ok_dyn_big_cells_protected_write() {
    let mut big = Big { a: [0; 64], c: Cell::new(0), d: 3 };
    let base = &raw mut big;
    let t: &dyn Tr = unsafe { &*base };
    assert!(f(base as *mut u8, t) == 3);
}
