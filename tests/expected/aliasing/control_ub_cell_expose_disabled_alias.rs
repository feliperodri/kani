// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A read through a pointer created from an integer whose only exposed candidate is a `Cell` made
//! from `s`, which a write through its parent has disabled. Miri: the read is local to `s`
//! (Disabled): UB.

use std::cell::Cell;

#[kani::proof]
fn control_ub_cell_expose_disabled_alias() {
    let mut x: u32 = 1;
    let base = &raw mut x;
    let s: &mut u32 = unsafe { &mut *base };
    let c: &Cell<u32> = unsafe { &*(s as *mut u32 as *const Cell<u32>) };
    let p = c as *const Cell<u32> as usize as *const u32;
    unsafe { *base = 2 };
    let _v = unsafe { *p };
}
