// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! As `wt1_young_cell_only_write_cand`, with the `Cell` made from the allocation's own pointer
//! (`&raw mut x`): Miri counts the `Cell` with its own age, younger than `r`, and the write
//! through `r` has no exposed tag that can perform it: UB. (The allocation's own tag is older than
//! `r` but is not exposed.)

use std::cell::Cell;

#[kani::proof]
fn tb_only_cell_expose_young_root_cell() {
    let mut x: u32 = 1;
    let base = &raw mut x;
    let d: &mut u32 = unsafe { &mut *base };
    let a = (d as *mut u32).expose_provenance();
    let r: &mut Cell<u32> = unsafe { &mut *std::ptr::with_exposed_provenance_mut::<Cell<u32>>(a) };
    unsafe { *base = 2 };
    let c: &Cell<u32> = unsafe { &*(base as *const Cell<u32>) };
    let _ = (c as *const Cell<u32>).expose_provenance();
    unsafe { *(r as *mut Cell<u32> as *mut u32) = 5 };
}
