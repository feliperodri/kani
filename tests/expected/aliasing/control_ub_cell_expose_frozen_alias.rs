// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A write through a pointer created from an integer whose only exposed candidate is a `Cell` made
//! from a shared reference `q` (Frozen). Miri: the `Cell` allows writes, but the write is local to
//! `q`, which is Frozen: UB. (A checker that records the exposure on `q` finds no candidate: UB
//! too.)

use std::cell::Cell;

#[kani::proof]
fn control_ub_cell_expose_frozen_alias() {
    let mut x: u32 = 1;
    let q: &u32 = &mut x;
    let c: &Cell<u32> = unsafe { &*(q as *const u32 as *const Cell<u32>) };
    let p = c as *const Cell<u32> as usize as *mut u32;
    unsafe { *p = 5 };
}
