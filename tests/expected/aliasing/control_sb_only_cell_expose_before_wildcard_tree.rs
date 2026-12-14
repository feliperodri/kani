// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control (Miri accepts): the `Cell` is made and exposed before the wildcard tree. Miri's
//! smallest exposed tag below `arg` is the `Cell`, older than the tree's root, so the protector
//! end skips the tree and `r` stays usable at x[0].

use std::cell::Cell;

fn protect(arg: &mut u32, wild: *mut u32) -> *mut u32 {
    *arg = 41;
    let c: &Cell<u32> = unsafe { &*(arg as *mut u32 as *const Cell<u32>) };
    let _ = c as *const Cell<u32> as usize;
    let r = unsafe { &mut *wild.wrapping_add(1) };
    (r as *mut u32).wrapping_sub(1)
}

#[kani::proof]
fn control_sb_only_cell_expose_before_wildcard_tree() {
    let mut x: [u32; 2] = [32, 33];
    let base = &mut x as *mut [u32; 2] as *mut u32;
    let wild = base as usize as *mut u32;
    let arg = unsafe { &mut *base };
    let ptr = protect(arg, wild);
    let _v = unsafe { *ptr };
}
