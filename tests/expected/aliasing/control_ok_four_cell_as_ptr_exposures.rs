// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control (Miri accepts): four exposures through `Cell::as_ptr`, each of which exposes a new
//! `Cell` tag (the retags of `as_ptr`'s and `UnsafeCell::get`'s `&self`), then a write through a
//! pointer created from the last address. With exposed `Cell`s as tags of their own, the
//! watched-tag monitor needs an exposure slot per exposed `Cell`: with its default three, the
//! fourth makes the write undecided; the tag table follows them all.

use std::cell::Cell;

#[kani::proof]
fn control_ok_four_cell_as_ptr_exposures() {
    let c = Cell::new(1u32);
    let _a1 = c.as_ptr() as usize;
    let _a2 = c.as_ptr() as usize;
    let _a3 = c.as_ptr() as usize;
    let a4 = c.as_ptr() as usize;
    unsafe { *(a4 as *mut u32) = 5 };
    assert_eq!(c.get(), 5);
}
