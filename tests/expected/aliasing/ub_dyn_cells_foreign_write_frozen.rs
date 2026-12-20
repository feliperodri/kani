// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ok_dyn_cells_foreign_write`: the write through the other pointer is to the byte
//! outside the cell, which the shared reference to the trait object holds frozen.
use std::cell::Cell;

trait Tr {
    fn get(&self) -> u8;
}

#[repr(C)]
struct S {
    a: u8,
    c: Cell<u8>,
}

impl Tr for S {
    fn get(&self) -> u8 {
        self.a + self.c.get()
    }
}

#[kani::proof]
fn ub_dyn_cells_foreign_write_frozen() {
    let mut x = S { a: 1, c: Cell::new(0) };
    let p = &raw mut x;
    let q: *const dyn Tr = p as *const S;
    let r: &dyn Tr = unsafe { &*q };
    unsafe { *(p as *mut u8) = 2 };
    assert!(r.get() == 2);
}
