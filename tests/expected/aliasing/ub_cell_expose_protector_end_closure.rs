// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The exposed child of a protected reference is a `Cell` (`&Cell<u32>` made from the protected
//! `&mut u32`). A wildcard tree is created after the protected tag but before the `Cell`. At the
//! protector's end Miri visits that tree (its root is older than the smallest exposed child, the
//! `Cell`) and disables its tag at [0]; reading through it afterwards is UB.

use std::cell::Cell;

#[kani::proof]
fn ub_cell_expose_protector_end_closure() {
    let mut x: [u32; 2] = [32, 33];
    let ref1 = &mut x;
    let base = ref1 as *mut [u32; 2] as *mut u32;
    let int = base as usize;
    let wild = int as *mut u32;
    let ref2 = unsafe { &mut *base };
    let protect = |arg4: &mut u32| -> *mut u32 {
        *arg4 = 41;
        let r = unsafe { &mut *wild.wrapping_add(1) };
        let c: &Cell<u32> = unsafe { &*(arg4 as *mut u32 as *const Cell<u32>) };
        let _ = c as *const Cell<u32> as usize;
        (r as *mut u32).wrapping_sub(1)
    };
    let ptr = protect(ref2);
    let _v = unsafe { *ptr };
}
