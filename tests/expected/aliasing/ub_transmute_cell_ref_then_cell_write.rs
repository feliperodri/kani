// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A transmute of a shared reference to an `UnsafeCell` into a shared reference to its contents:
// Miri retags the value at the destination type, where the bytes are frozen, so a write through
// the `UnsafeCell` disables the new reference, and the read through it is undefined behavior.
// Without the retag, the new reference would keep the tag of the `UnsafeCell` reference, which
// the write does not disable.
use std::cell::UnsafeCell;

#[kani::proof]
fn ub_transmute_cell_ref_then_cell_write() {
    let c = UnsafeCell::new(5u32);
    let r: &UnsafeCell<u32> = &c;
    let s: &u32 = unsafe { std::mem::transmute(r) };
    unsafe { *r.get() = 6 };
    assert_eq!(*s, 6);
}
