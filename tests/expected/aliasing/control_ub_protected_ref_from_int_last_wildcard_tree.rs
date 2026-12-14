// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The control of `ub_protected_ref_from_int_past_wildcard_trees`: after twelve references created
//! from the integer, the protected argument is the root of the thirteenth wildcard tree, for which
//! the watched-tag monitor has room, so the checks report the write that disables it while it is
//! protected.
use std::ptr;

#[inline(never)]
fn f(y: &mut u8, z: *mut u8) {
    unsafe { *z = 1 };
    let _ = y;
}

macro_rules! tree {
    ($addr:expr) => {{
        let r: &u8 = unsafe { &*ptr::with_exposed_provenance::<u8>($addr) };
        let _ = *r;
    }};
}

#[kani::proof]
fn control_ub_protected_ref_from_int_last_wildcard_tree() {
    let mut v = 0u8;
    let z = &raw mut v;
    let addr = z.expose_provenance();
    // Twelve references created from the integer, each the root of its own wildcard tree.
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
    unsafe { f(std::mem::transmute(ptr::with_exposed_provenance_mut::<u8>(addr)), z) };
}
