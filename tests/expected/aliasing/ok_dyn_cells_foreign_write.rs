// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reference to a trait object whose value has a `Cell`: the vtable names the type, so
//! the checks know which bytes the reference holds as cells. A write through another pointer to
//! the cell leaves the reference usable.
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
fn ok_dyn_cells_foreign_write() {
    let mut x = S { a: 1, c: Cell::new(0) };
    let p = &raw mut x;
    let q: *const dyn Tr = p as *const S;
    let r: &dyn Tr = unsafe { &*q };
    unsafe { *(p as *mut u8).add(1) = 2 };
    assert!(r.get() == 3);
}
