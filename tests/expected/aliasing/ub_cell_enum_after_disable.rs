// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reference to an enum that contains an `UnsafeCell` reads nothing when it is created,
//! but reading the discriminant through it after its parent was disabled is undefined behavior.
use std::cell::Cell;

#[kani::proof]
fn ub_cell_enum_after_disable() {
    let mut x: Option<Cell<u8>> = Some(Cell::new(0));
    let p = &mut x as *mut Option<Cell<u8>>;
    let r1: &mut Option<Cell<u8>> = unsafe { &mut *p };
    *r1 = Some(Cell::new(1));
    unsafe { *p = None };
    let r2: &Option<Cell<u8>> = &*r1;
    let _ = r2.is_some();
}
