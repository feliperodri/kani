// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reborrow of a `dyn` value through a pointer whose tag a write through its parent
//! disabled. Which bytes it reads depends on the concrete type, which the checks do not know:
//! creating the (never used) reference over the tracked byte must fail as unsupported.
use std::fmt::Debug;

#[kani::proof]
fn ub_unmodeled_cells_dyn() {
    let mut x: u32 = 5;
    let p = &mut x as *mut u32;
    let r1: &mut u32 = unsafe { &mut *p };
    let q: *const dyn Debug = r1 as *mut u32 as *const u32 as *const dyn Debug;
    unsafe { *p = 1 };
    let r2: &dyn Debug = unsafe { &*q };
    let _t = r2 as *const dyn Debug;
}
