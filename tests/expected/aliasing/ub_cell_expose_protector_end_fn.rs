// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `pe1_cell_closure` with a plain function instead of the closure. The protected `&mut u32`
//! argument `arg` gets a `Cell` child `c`, created after the wildcard tree rooted at `r`, and only
//! `c` is exposed. At the end of `arg`'s protector Miri visits `r`'s tree (its root is older than
//! `c`, the smallest exposed tag below `arg`) and disables `r` at x[0]; the read through `r`'s
//! tag afterwards is UB.

use std::cell::Cell;

fn protect(arg: &mut u32, wild: *mut u32) -> *mut u32 {
    *arg = 41;
    let r = unsafe { &mut *wild.wrapping_add(1) };
    let c: &Cell<u32> = unsafe { &*(arg as *mut u32 as *const Cell<u32>) };
    let _ = c as *const Cell<u32> as usize;
    (r as *mut u32).wrapping_sub(1)
}

#[kani::proof]
fn ub_cell_expose_protector_end_fn() {
    let mut x: [u32; 2] = [32, 33];
    let base = &mut x as *mut [u32; 2] as *mut u32;
    let wild = base as usize as *mut u32;
    let arg = unsafe { &mut *base };
    let ptr = protect(arg, wild);
    let _v = unsafe { *ptr };
}
