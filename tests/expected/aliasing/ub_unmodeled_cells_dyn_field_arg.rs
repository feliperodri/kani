// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `&dyn` field of a struct passed by value is retagged, with a protector, when the function
//! starts, so a write through the pointer it comes from is undefined behavior even though the
//! field is never used. The checks do not know which of its bytes are cells (so which are
//! protected): its retag must fail as unsupported.
use std::fmt::Debug;

struct W<'a>(&'a dyn Debug, u8);

#[inline(never)]
fn f(_w: W<'_>, p: *mut u32) {
    unsafe { *p = 7 };
}

#[kani::proof]
fn ub_unmodeled_cells_dyn_field_arg() {
    let mut x: u32 = 5;
    let p = &mut x as *mut u32;
    let r: &u32 = unsafe { &*p };
    f(W(r, 0), p);
}
