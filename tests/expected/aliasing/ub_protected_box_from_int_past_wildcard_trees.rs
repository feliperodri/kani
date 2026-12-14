// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The `Box` form of `ub_protected_ref_from_int_past_wildcard_trees`: `Box::from_raw` of a pointer
//! created from an integer, after thirteen references created from it (thirteen wildcard trees),
//! is the call's argument, so the protected retag of `b` at `f`'s entry is the root of a
//! fourteenth tree, which gets the unknown tag. The write through `z` while `f` runs disables
//! `b` while it is protected: undefined behavior. The checks must fail on a check they cannot
//! decide (the watched-tag monitor) or report the write (the tag-table monitor), never verify.
use std::ptr;

#[inline(never)]
fn f(b: Box<u8>, z: *mut u8) {
    unsafe { *z = 1 };
    std::mem::forget(b);
}

macro_rules! tree {
    ($addr:expr) => {{
        let r: &u8 = unsafe { &*ptr::with_exposed_provenance::<u8>($addr) };
        let _ = *r;
    }};
}

#[kani::proof]
fn ub_protected_box_from_int_past_wildcard_trees() {
    let z = Box::into_raw(Box::new(0u8));
    let addr = z.expose_provenance();
    // Thirteen references created from the integer, each the root of its own wildcard tree.
    tree!(addr);
    tree!(addr);
    tree!(addr);
    tree!(addr);
    tree!(addr);
    tree!(addr);
    tree!(addr);
    tree!(addr);
    tree!(addr);
    tree!(addr);
    tree!(addr);
    tree!(addr);
    tree!(addr);
    f(unsafe { Box::from_raw(ptr::with_exposed_provenance_mut::<u8>(addr)) }, z);
    unsafe { drop(Box::from_raw(z)) };
}
