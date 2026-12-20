// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ok_dyn_upcast_second_supertrait_cells`: the write through the other pointer is to
//! the byte outside the cell, which the upcast shared reference holds frozen.
use std::cell::Cell;

trait First {
    fn first(&self) -> u8 {
        0
    }
}
trait Second {
    fn get(&self) -> u8;
}
trait Both: First + Second {}

#[repr(C)]
struct S {
    a: u8,
    c: Cell<u8>,
}

impl First for S {}
impl Second for S {
    fn get(&self) -> u8 {
        self.a + self.c.get()
    }
}
impl Both for S {}

#[kani::proof]
fn ub_dyn_upcast_second_supertrait_frozen() {
    let mut x = S { a: 1, c: Cell::new(0) };
    let p = &raw mut x;
    let q: *const dyn Both = p as *const S;
    let up: *const dyn Second = q;
    let r: &dyn Second = unsafe { &*up };
    unsafe { *(p as *mut u8) = 2 };
    assert!(r.get() == 2);
}
