// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control (Miri accepts): four exposures through `Cell::as_ptr`, each of which exposes a new
//! `Cell` tag (the retags of `as_ptr`'s and `UnsafeCell::get`'s `&self`), then a write through a
//! pointer created from the last address. With exposed `Cell`s as tags of their own, the
//! watched-tag monitor would need an exposure slot per exposed `Cell`, and with its default three
//! the fourth would make the write undecided. It records each exposure on what the `Cell` was
//! reborrowed from instead, here the root, since no wildcard tree was created after it (the age
//! rule for exposed `Cell`s), and verifies the harness. The tag-table fallback follows them all.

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
