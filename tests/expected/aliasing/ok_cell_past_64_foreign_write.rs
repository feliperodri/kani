// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reference to a value whose `UnsafeCell` lies past its first 64 bytes: a write through
//! another pointer to the cell's byte leaves the reference usable (its permission there is that of
//! a cell), and reading through it afterwards is fine.
use std::cell::Cell;

#[repr(C)]
struct Big {
    a: [u8; 64],
    c: Cell<u8>,
    d: u8,
}

#[kani::proof]
fn ok_cell_past_64_foreign_write() {
    let mut x = Big { a: [0; 64], c: Cell::new(0), d: 0 };
    let p = &raw mut x;
    let r: &Big = unsafe { &*p };
    unsafe { *(p as *mut u8).add(64) = 1 };
    assert!(r.c.get() == 1);
    assert!(r.d == 0);
}
