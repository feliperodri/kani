// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `&dyn` argument is protected while the function runs, so a write through the pointer it
//! comes from is undefined behavior even though the argument is never used. The checks do not
//! know which of its bytes are cells (so which are protected): its retag must fail as
//! unsupported.
use std::fmt::Debug;

#[inline(never)]
fn f(_d: &dyn Debug, p: *mut u32) {
    unsafe { *p = 7 };
}

#[kani::proof]
fn ub_unmodeled_cells_dyn_arg() {
    let mut x: u32 = 5;
    let p = &mut x as *mut u32;
    let r: &u32 = unsafe { &*p };
    f(r, p);
}
