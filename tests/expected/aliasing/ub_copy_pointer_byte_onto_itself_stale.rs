// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
#![feature(core_intrinsics)]
#![allow(internal_features)]
//! `ok_copy_pointer_byte_onto_itself` with the pointer's tag disabled by a write through its
//! parent before its use: undefined behavior.
#[kani::proof]
fn ub_copy_pointer_byte_onto_itself_stale() {
    let mut x = 7u32;
    let base = &raw mut x;
    let mut s: *mut u32 = unsafe { &mut *base };
    let b = (&raw mut s).cast::<u8>();
    unsafe {
        std::intrinsics::copy(b.wrapping_add(3), b.wrapping_add(3), 1);
        *base = 1;
        *s = 2;
    }
}
