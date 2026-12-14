// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control (Miri accepts): as `wt1_young_cell_only_write_cand`, but `c` is made before `r` (and
//! exposed after it). Its age is its creation, older than `r`, so it can perform the write.

use std::cell::Cell;

#[kani::proof]
fn control_ok_cell_made_before_wildcard_write() {
    let mut x: u32 = 1;
    let s: &mut u32 = &mut x;
    let sp = s as *mut u32;
    let d: &mut u32 = unsafe { &mut *sp };
    let c: &Cell<u32> = unsafe { &*(sp as *const Cell<u32>) };
    let a = (d as *mut u32).expose_provenance();
    let r: &mut Cell<u32> = unsafe { &mut *std::ptr::with_exposed_provenance_mut::<Cell<u32>>(a) };
    unsafe { *sp = 2 };
    let _ = (c as *const Cell<u32>).expose_provenance();
    unsafe { *(r as *mut Cell<u32> as *mut u32) = 5 };
}
