// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ok_enum_one_variant_cell_foreign_write`: the write through the other pointer is to
//! the variant's field outside the cell, which the shared reference holds frozen.
use std::cell::Cell;

enum E {
    A(u8, Cell<u8>),
}

#[kani::proof]
fn ub_enum_one_variant_frozen_foreign_write() {
    let mut x = E::A(0, Cell::new(0));
    let p = &raw mut x;
    let byte: *mut u8 = match unsafe { &mut *p } {
        E::A(v, _) => v,
    };
    let r: &E = unsafe { &*p };
    unsafe { *byte = 1 };
    match r {
        E::A(v, _) => assert!(*v == 1),
    }
}
