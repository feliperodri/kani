// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function that writes through a `Cell` aliasing its shared reference argument: the write
//! breaks the reference's protector. A `Cell` write is a write, so the function keeps its entry
//! tags and protectors.

use std::cell::Cell;

#[inline(never)]
fn set_then_read(a: &i32, c: &Cell<i32>) -> i32 {
    c.set(1);
    *a
}

#[kani::proof]
fn ub_read_only_callee_cell_write() {
    let mut x = 0;
    let p = &raw mut x;
    let a = unsafe { &*p };
    let c = unsafe { &*(p as *const Cell<i32>) };
    let _ = set_then_read(a, c);
}
