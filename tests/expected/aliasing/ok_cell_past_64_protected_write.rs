// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function gets a shared reference to a value whose `UnsafeCell` lies past its first 64 bytes,
//! and writes the cell's byte through a raw pointer while the reference is protected: a cell's
//! bytes allow it.
use std::cell::Cell;

#[repr(C)]
struct Big {
    a: [u8; 64],
    c: Cell<u8>,
    d: u8,
}

#[inline(never)]
fn f(raw: *mut u8, b: &Big) -> u8 {
    unsafe { *raw.add(64) = 1 };
    b.d
}

#[kani::proof]
fn ok_cell_past_64_protected_write() {
    let mut big = Big { a: [0; 64], c: Cell::new(0), d: 0 };
    let base = &raw mut big;
    let b = unsafe { &*base };
    assert!(f(base as *mut u8, b) == 0);
}
