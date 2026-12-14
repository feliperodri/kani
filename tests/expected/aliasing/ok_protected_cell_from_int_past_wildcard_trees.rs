// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A protected `&Cell` argument created from an integer, after thirteen references created from
//! it (thirteen wildcard trees), and a write through `z` while `f` runs: a `&Cell` allows foreign
//! writes, so there is no undefined behavior. The watched-tag monitor gives a `Cell` no tag of its
//! own, so a protected one it cannot watch loses nothing, and the checks still decide the harness.
use std::cell::Cell;
use std::ptr;

#[inline(never)]
fn f(c: &Cell<u8>, z: *mut u8) {
    unsafe { *z = 1 };
    let _ = c;
}

macro_rules! tree {
    ($addr:expr) => {{
        let r: &u8 = unsafe { &*ptr::with_exposed_provenance::<u8>($addr) };
        let _ = *r;
    }};
}

#[kani::proof]
fn ok_protected_cell_from_int_past_wildcard_trees() {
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
