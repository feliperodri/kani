// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A write through a reference of a wildcard tree (`r`) must be able to come from an exposed tag
//! that is older than the tree's root and allows writes. `d`, exposed to create `r`, is disabled
//! before the write (`r`, a `&mut Cell`, is interior-mutable and survives that write); the only
//! other exposed tag is the `Cell` `c`, made from `s` after `r`. Miri counts `c` with its own age,
//! younger than `r`: no exposed tag can perform the write, UB. (`s` itself is older than `r` but
//! is not exposed.)

use std::cell::Cell;

#[kani::proof]
fn tb_only_cell_expose_young_wildcard_write() {
    let mut x: u32 = 1;
    let s: &mut u32 = &mut x;
    let sp = s as *mut u32;
    let d: &mut u32 = unsafe { &mut *sp };
    let a = (d as *mut u32).expose_provenance();
    let r: &mut Cell<u32> = unsafe { &mut *std::ptr::with_exposed_provenance_mut::<Cell<u32>>(a) };
    unsafe { *sp = 2 };
    let c: &Cell<u32> = unsafe { &*(sp as *const Cell<u32>) };
    let _ = (c as *const Cell<u32>).expose_provenance();
    unsafe { *(r as *mut Cell<u32> as *mut u32) = 5 };
}
