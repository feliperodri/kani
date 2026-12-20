// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reference to a struct whose unsized tail is a slice of `Cell`s, after a frozen
//! header: a write through another pointer to a cell of the tail leaves the reference usable.
use std::cell::Cell;

#[repr(C)]
struct Tail<T: ?Sized> {
    h: u32,
    t: T,
}

#[kani::proof]
fn ok_slice_tail_cells_foreign_write() {
    let mut x: Tail<[Cell<u8>; 2]> = Tail { h: 7, t: [Cell::new(0), Cell::new(0)] };
    let p = &raw mut x;
    let r: &Tail<[Cell<u8>]> = unsafe { &*(p as *const Tail<[Cell<u8>]>) };
    unsafe { *(p as *mut u8).add(5) = 1 };
    assert!(r.t[1].get() == 1);
    assert!(r.h == 7);
}
