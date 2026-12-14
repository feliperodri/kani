// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A transmute into an integer of a mutable reference that a write through its parent has
// disabled: Miri's retag at the source type reads through the reference, which is undefined
// behavior even though the integer is never used as a pointer.
#[kani::proof]
fn ub_transmute_disabled_ref_to_int() {
    let mut x = 0i32;
    let p = &raw mut x;
    let r: &mut i32 = unsafe { &mut *p };
    unsafe { *p = 1 };
    let _i: usize = unsafe { std::mem::transmute(r) };
}
