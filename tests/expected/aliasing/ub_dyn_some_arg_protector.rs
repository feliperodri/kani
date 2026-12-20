// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The `Some` counterpart of `ok_dyn_cells_not_covered`: the reference inside an
//! `Option<&dyn _>` argument that is `Some` is retagged, with a protector, when the function
//! starts, so a write through the pointer it comes from is undefined behavior even though it is
//! never used. Its cells come from its vtable.
use std::fmt::Debug;

#[inline(never)]
fn f(_o: Option<&dyn Debug>, p: *mut u32) {
    unsafe { *p = 7 };
}

#[kani::proof]
fn ub_dyn_some_arg_protector() {
    let mut x: u32 = 5;
    let p = &mut x as *mut u32;
    let r: &u32 = unsafe { &*p };
    f(Some(r), p);
}
