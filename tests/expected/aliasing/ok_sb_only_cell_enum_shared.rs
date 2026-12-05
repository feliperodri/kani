// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! An enum with several variants that contains an `UnsafeCell` is one `UnsafeCell` to Tree
//! Borrows: a shared reference to it reads nothing when it is created and may write any of its
//! bytes, and a mutable reference to it tolerates writes through its parent. Stacked Borrows
//! rejects the reborrow through the mutable reference after the write through its parent.
use std::cell::Cell;

#[kani::proof]
fn sb_only_cell_enum_shared() {
    let mut x: Option<Cell<u8>> = Some(Cell::new(0));
    let p = &mut x as *mut Option<Cell<u8>>;
    let r1: &mut Option<Cell<u8>> = unsafe { &mut *p };
    unsafe { *p = Some(Cell::new(1)) };
    let r2: &Option<Cell<u8>> = &*r1;
    if let Some(c) = r2 {
        c.set(2);
    }
    assert!(matches!(unsafe { &*p }, Some(c) if c.get() == 2));
}
