// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ok_slice_tail_cells_foreign_write`: the write through the other pointer is to the
//! frozen header, so reading the header through the reference afterwards is undefined behavior.
use std::cell::Cell;

#[repr(C)]
struct Tail<T: ?Sized> {
    h: u32,
    t: T,
}

#[kani::proof]
fn ub_slice_tail_cells_header_write() {
    let mut x: Tail<[Cell<u8>; 2]> = Tail { h: 7, t: [Cell::new(0), Cell::new(0)] };
    let p = &raw mut x;
    let r: &Tail<[Cell<u8>]> = unsafe { &*(p as *const Tail<[Cell<u8>]>) };
    unsafe { *(p as *mut u8) = 1 };
    assert!(r.h != 7);
}
