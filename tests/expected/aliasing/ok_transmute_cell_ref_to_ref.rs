// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A transmute of a shared reference to an `UnsafeCell` into a shared reference to its contents:
// Miri retags the value at the source type, where the bytes are interior mutable, and then at the
// destination type, where they are frozen. The checks perform both retags, each through a pointer
// to its own pointee type. Miri accepts the program.
use std::cell::UnsafeCell;

#[kani::proof]
fn ok_transmute_cell_ref_to_ref() {
    let c = UnsafeCell::new(5u32);
    let r: &UnsafeCell<u32> = &c;
    let s: &u32 = unsafe { std::mem::transmute(r) };
    assert_eq!(*s, 5);
    unsafe { *c.get() = 6 };
    assert_eq!(unsafe { *c.get() }, 6);
}
