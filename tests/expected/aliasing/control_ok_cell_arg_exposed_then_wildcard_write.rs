// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A protected `&Cell` argument, exposed in the callee, then a wildcard tree made from its address
//! and used after the call returns. The `Cell`'s protector end performs no access in Miri, so the
//! tree is untouched; the write through the tree's reference is allowed. Miri accepts.

use std::cell::Cell;

#[inline(never)]
fn expose(c: &Cell<u32>) -> usize {
    c as *const Cell<u32> as usize
}

#[kani::proof]
fn control_ok_cell_arg_exposed_then_wildcard_write() {
    let x = Cell::new(1u32);
    let a = expose(&x);
    let r: &mut u32 = unsafe { &mut *std::ptr::with_exposed_provenance_mut::<u32>(a) };
    *r = 7;
    assert_eq!(x.get(), 7);
}
