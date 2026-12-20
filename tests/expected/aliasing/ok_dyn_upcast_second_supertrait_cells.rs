// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A trait object upcast to its second supertrait gets the vtable of that supertrait for the same
//! type, a vtable of its own: it names the same cells, so a write to the cell through another
//! pointer leaves the upcast reference usable.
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
fn ok_dyn_upcast_second_supertrait_cells() {
    let mut x = S { a: 1, c: Cell::new(0) };
    let p = &raw mut x;
    let q: *const dyn Both = p as *const S;
    let up: *const dyn Second = q;
    let r: &dyn Second = unsafe { &*up };
    unsafe { *(p as *mut u8).add(1) = 2 };
    assert!(r.get() == 3);
}
