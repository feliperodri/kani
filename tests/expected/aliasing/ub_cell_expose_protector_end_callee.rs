// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The `Cell` is made and exposed by a function `expose_cell` that `protect` calls with a raw
//! pointer carrying the protected argument's tag; `expose_cell` returns nothing, so the tags it
//! created are unreachable except through the exposure. Miri keeps the exposed `Cell`: at the end
//! of `arg`'s protector the smallest exposed tag below `arg` is that `Cell`, younger than the
//! wildcard tree's root, so the tree is visited, `r` is disabled at x[0], and the read afterwards
//! is UB.

use std::cell::Cell;

#[inline(never)]
fn expose_cell(p: *mut u32) {
    let c: &Cell<u32> = unsafe { &*(p as *const Cell<u32>) };
    let _ = c as *const Cell<u32> as usize;
}

fn protect(arg: &mut u32, wild: *mut u32) -> *mut u32 {
    *arg = 41;
    let r = unsafe { &mut *wild.wrapping_add(1) };
    expose_cell(arg as *mut u32);
    (r as *mut u32).wrapping_sub(1)
}

#[kani::proof]
fn ub_cell_expose_protector_end_callee() {
    let mut x: [u32; 2] = [32, 33];
    let base = &mut x as *mut [u32; 2] as *mut u32;
    let wild = base as usize as *mut u32;
    let arg = unsafe { &mut *base };
    let ptr = protect(arg, wild);
    let _v = unsafe { *ptr };
}
