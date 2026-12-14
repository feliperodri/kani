// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The exposed `Cell` is made from `m`, a reborrow of the protected argument created before the
//! wildcard tree; the `Cell` itself is created after it. Miri's smallest exposed tag below `arg`
//! is the `Cell`, younger than the tree's root, so the protector end visits the tree and
//! disables `r` at x[0]: the read afterwards is UB.

use std::cell::Cell;

fn protect(arg: &mut u32, wild: *mut u32) -> *mut u32 {
    *arg = 41;
    let m: &mut u32 = &mut *arg;
    let r = unsafe { &mut *wild.wrapping_add(1) };
    let c: &Cell<u32> = unsafe { &*(m as *mut u32 as *const Cell<u32>) };
    let _ = c as *const Cell<u32> as usize;
    (r as *mut u32).wrapping_sub(1)
}

#[kani::proof]
fn ub_cell_expose_protector_end_reborrow() {
    let mut x: [u32; 2] = [32, 33];
    let base = &mut x as *mut [u32; 2] as *mut u32;
    let wild = base as usize as *mut u32;
    let arg = unsafe { &mut *base };
    let ptr = protect(arg, wild);
    let _v = unsafe { *ptr };
}
