// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A protected `&mut` argument created from an integer, after thirteen references created from
//! the same integer. Each of those is the root of a wildcard tree, and the watched-tag monitor has
//! room for thirteen: the argument, the root of a fourteenth, gets the unknown tag, so no slot can
//! watch it. The write through `z` while `f` runs is foreign to it and disables it while it is
//! protected: undefined behavior. The transmute is the call's argument (no block around it), so
//! the protected retag at `f`'s entry is the first retag of the pointer.
//!
//! The checks must not verify this harness. The watched-tag monitor fails closed once it loses a
//! protected reference; the tag-table monitor reports the write, with a check it cannot decide for
//! the order of the exposed pointers. Both fail on a check the checks cannot decide, which is what
//! the expected output pins.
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
fn ub_protected_ref_from_int_past_wildcard_trees() {
    let mut v = 0u8;
    let z = &raw mut v;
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
    unsafe { f(std::mem::transmute(ptr::with_exposed_provenance_mut::<u8>(addr)), z) };
}
