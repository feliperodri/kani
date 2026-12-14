// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control (Miri accepts): the `Cell` `c` is made before the wildcard tree; after the tree, a
//! method call on it (`c.set`) retags it into a new `Cell` tag, and then `c` itself is exposed.
//! The exposed tag is `c`, older than the tree's root: the protector end skips the tree.

use std::cell::Cell;

fn protect(arg: &mut u32, wild: *mut u32) -> *mut u32 {
    *arg = 41;
    let c: &Cell<u32> = unsafe { &*(arg as *mut u32 as *const Cell<u32>) };
    let r = unsafe { &mut *wild.wrapping_add(1) };
    let _ = c.get();
    let _ = c as *const Cell<u32> as usize;
    (r as *mut u32).wrapping_sub(1)
}

#[kani::proof]
fn control_sb_only_cell_method_then_expose() {
    let mut x: [u32; 2] = [32, 33];
    let base = &mut x as *mut [u32; 2] as *mut u32;
    let wild = base as usize as *mut u32;
    let arg = unsafe { &mut *base };
    let ptr = protect(arg, wild);
    let _v = unsafe { *ptr };
}
