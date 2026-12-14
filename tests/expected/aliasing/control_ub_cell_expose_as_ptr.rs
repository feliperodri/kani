// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! As `pe2_cell_fn`, with the exposure written as library code does it: `Cell::from_mut` and
//! `Cell::as_ptr`, whose `&self` retags create the exposed `Cell` tag after the wildcard tree.
//! Miri: UB (the protector end visits the tree and disables `r` at x[0]).

use std::cell::Cell;

fn protect(arg: &mut u32, wild: *mut u32) -> *mut u32 {
    *arg = 41;
    let r = unsafe { &mut *wild.wrapping_add(1) };
    let c: &Cell<u32> = Cell::from_mut(arg);
    let _ = c.as_ptr() as usize;
    (r as *mut u32).wrapping_sub(1)
}

#[kani::proof]
fn control_ub_cell_expose_as_ptr() {
    let mut x: [u32; 2] = [32, 33];
    let base = &mut x as *mut [u32; 2] as *mut u32;
    let wild = base as usize as *mut u32;
    let arg = unsafe { &mut *base };
    let ptr = protect(arg, wild);
    let _v = unsafe { *ptr };
}
