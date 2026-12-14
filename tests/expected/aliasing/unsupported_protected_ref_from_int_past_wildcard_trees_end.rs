// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! As `ub_protected_ref_from_int_past_wildcard_trees`, but `f` does not write: the write through
//! `z` comes after `f` returned, when `y` is no longer protected, so there is no undefined
//! behavior. The protected argument of `f`, the root of a fourteenth wildcard tree, gets the
//! unknown tag, and the watched-tag monitor, which then cannot tell what its protector forbade,
//! fails closed at the end of that protector. The tag-table monitor cannot decide the end of a
//! protector in a wildcard tree either (the order of the exposed pointers).
use std::ptr;

#[inline(never)]
fn f(y: &mut u8) {
    let _ = y;
}

macro_rules! tree {
    ($addr:expr) => {{
        let r: &u8 = unsafe { &*ptr::with_exposed_provenance::<u8>($addr) };
        let _ = *r;
    }};
}

#[kani::proof]
fn unsupported_protected_ref_from_int_past_wildcard_trees_end() {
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
    unsafe { f(std::mem::transmute(ptr::with_exposed_provenance_mut::<u8>(addr))) };
    unsafe { *z = 1 };
}
