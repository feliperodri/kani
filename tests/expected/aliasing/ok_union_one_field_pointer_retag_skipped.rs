// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Miri does not retag the mutable reference in a union passed by value: the callee writes through
//! the tag the caller's reborrow has, and the caller's reference, its parent, reads the new value
//! after the call.
union MutSlot<'a> {
    r: std::mem::ManuallyDrop<&'a mut i32>,
}

fn write(mut s: MutSlot<'_>) {
    unsafe { **s.r = 3 };
}

#[kani::proof]
fn ok_union_one_field_pointer_retag_skipped() {
    let mut x = 0i32;
    let r = &mut x;
    write(MutSlot { r: std::mem::ManuallyDrop::new(&mut *r) });
    assert!(*r == 3);
}
