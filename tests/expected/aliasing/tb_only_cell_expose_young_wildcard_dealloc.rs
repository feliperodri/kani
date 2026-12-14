// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! As `wt1_young_cell_only_write_cand`, with the write replaced by the deallocation of the Box
//! through `r`'s tree (`Box::from_raw` of `r`'s pointer, then drop). Miri: UB, no exposed tag can
//! perform the deallocation's write.

use std::cell::Cell;

#[kani::proof]
fn tb_only_cell_expose_young_wildcard_dealloc() {
    let b: *mut u32 = Box::into_raw(Box::new(1u32));
    let s: &mut u32 = unsafe { &mut *b };
    let sp = s as *mut u32;
    let d: &mut u32 = unsafe { &mut *sp };
    let a = (d as *mut u32).expose_provenance();
    let r: &mut Cell<u32> = unsafe { &mut *std::ptr::with_exposed_provenance_mut::<Cell<u32>>(a) };
    unsafe { *sp = 2 };
    let c: &Cell<u32> = unsafe { &*(sp as *const Cell<u32>) };
    let _ = (c as *const Cell<u32>).expose_provenance();
    unsafe { drop(Box::from_raw(r as *mut Cell<u32>)) };
}
