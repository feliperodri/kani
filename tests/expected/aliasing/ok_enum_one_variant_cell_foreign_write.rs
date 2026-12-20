// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reference to a single-variant enum holding a `Cell`: Miri locates the cell inside the
//! variant's fields, so a write to it through another pointer leaves the reference usable.
use std::cell::Cell;

enum E {
    A(u8, Cell<u8>),
}

#[kani::proof]
fn ok_enum_one_variant_cell_foreign_write() {
    let mut x = E::A(0, Cell::new(0));
    let p = &raw mut x;
    let cell: *const Cell<u8> = match unsafe { &*p } {
        E::A(_, c) => c,
    };
    let r: &E = unsafe { &*p };
    unsafe { (*cell).set(1) };
    match r {
        E::A(v, c) => assert!(*v == 0 && c.get() == 1),
    }
}
