// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `Cell` of a `Cell`: `c1` is made from the protected argument before the wildcard tree, `c2`
//! from `c1` after it, and only `c2` is exposed. Miri's smallest exposed tag below `arg` is `c2`,
//! younger than the tree's root: the protector end disables `r` at x[0], and the read afterwards
//! is UB.

use std::cell::Cell;

fn protect(arg: &mut u32, wild: *mut u32) -> *mut u32 {
    *arg = 41;
    let c1: &Cell<u32> = unsafe { &*(arg as *mut u32 as *const Cell<u32>) };
    let r = unsafe { &mut *wild.wrapping_add(1) };
    let c2: &Cell<u32> = unsafe { &*(c1 as *const Cell<u32>) };
    let _ = c2 as *const Cell<u32> as usize;
    (r as *mut u32).wrapping_sub(1)
}

#[kani::proof]
fn ub_cell_expose_protector_end_cell_of_cell() {
    let mut x: [u32; 2] = [32, 33];
    let base = &mut x as *mut [u32; 2] as *mut u32;
    let wild = base as usize as *mut u32;
    let arg = unsafe { &mut *base };
    let ptr = protect(arg, wild);
    let _v = unsafe { *ptr };
}
