// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A trait object upcast to its supertrait keeps its value's type: the supertrait's vtable for that
//! type names the same cells, so a write to the cell through another pointer leaves the upcast
//! reference usable.
use std::cell::Cell;

trait Base {
    fn get(&self) -> u8;
}
trait Sub: Base {
    fn other(&self) -> u8 {
        0
    }
}

#[repr(C)]
struct S {
    a: u8,
    c: Cell<u8>,
}

impl Base for S {
    fn get(&self) -> u8 {
        self.a + self.c.get()
    }
}
impl Sub for S {}

#[kani::proof]
fn ok_dyn_upcast_cells_foreign_write() {
    let mut x = S { a: 1, c: Cell::new(0) };
    let p = &raw mut x;
    let q: *const dyn Sub = p as *const S;
    let up: *const dyn Base = q;
    let r: &dyn Base = unsafe { &*up };
    unsafe { *(p as *mut u8).add(1) = 2 };
    assert!(r.get() == 3);
}
