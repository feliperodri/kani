// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reference to a struct whose only field is a trait object: the value behind it starts
//! at offset 0, its vtable names its type, and a write to its cell through another pointer leaves
//! the reference usable.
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

struct W<T: ?Sized> {
    t: T,
}

#[kani::proof]
fn ok_dyn_tail_struct_cells() {
    let mut x = W { t: S { a: 1, c: Cell::new(0) } };
    let p = &raw mut x;
    let q: *const W<dyn Tr> = p as *const W<S>;
    let r: &W<dyn Tr> = unsafe { &*q };
    unsafe { *(p as *mut u8).add(1) = 2 };
    assert!(r.t.get() == 3);
}
