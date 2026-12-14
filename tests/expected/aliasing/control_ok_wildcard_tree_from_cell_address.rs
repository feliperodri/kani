// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control (Miri accepts): a wildcard tree rooted at a mutable reference made from the address of
//! an exposed `Cell`; writes through it and through the `Cell`.

use std::cell::Cell;

#[kani::proof]
fn control_ok_wildcard_tree_from_cell_address() {
    let mut x: u32 = 1;
    let s: &mut u32 = &mut x;
    let c: &Cell<u32> = unsafe { &*(s as *mut u32 as *const Cell<u32>) };
    let a = c as *const Cell<u32> as usize;
    let r: &mut u32 = unsafe { &mut *(a as *mut u32) };
    *r = 4;
    c.set(5);
}
