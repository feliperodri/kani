// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control: a shared reborrow of a struct with a known cell layout, through a reference that a
//! write through its parent disabled, is undefined behavior at the retag (it reads the byte
//! outside the cell) even though the new reference is never used. This retag was already checked
//! before the unmodeled retags were, and must stay checked.
use std::cell::Cell;

struct S {
    a: u8,
    c: Cell<u8>,
}

#[kani::proof]
fn ctl_ub_retag_unused_cell_mask() {
    let mut x = S { a: 0, c: Cell::new(0) };
    let p = &mut x as *mut S;
    let r1: &mut S = unsafe { &mut *p };
    unsafe { (*p).a = 1 };
    let r2: &S = &*r1;
    let _q = r2 as *const S;
}
