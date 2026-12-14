// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control (Miri accepts): two `Cell`s of the protected argument, `c1` made before the wildcard
//! tree and `c2` after it; only `c1` is exposed, after `c2` is made. The smallest exposed tag
//! below `arg` is `c1`, older than the tree's root: the protector end skips the tree.

use std::cell::Cell;

fn protect(arg: &mut u32, wild: *mut u32) -> *mut u32 {
    *arg = 41;
    let c1: &Cell<u32> = unsafe { &*(arg as *mut u32 as *const Cell<u32>) };
    let r = unsafe { &mut *wild.wrapping_add(1) };
    let c2: &Cell<u32> = unsafe { &*(arg as *mut u32 as *const Cell<u32>) };
    let _ = c2.get();
    let _ = c1 as *const Cell<u32> as usize;
    (r as *mut u32).wrapping_sub(1)
}

#[kani::proof]
fn control_sb_only_two_cells_old_exposed() {
    let mut x: [u32; 2] = [32, 33];
    let base = &mut x as *mut [u32; 2] as *mut u32;
    let wild = base as usize as *mut u32;
    let arg = unsafe { &mut *base };
    let ptr = protect(arg, wild);
    let _v = unsafe { *ptr };
}
