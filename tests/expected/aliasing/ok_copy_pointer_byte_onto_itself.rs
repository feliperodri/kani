// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
#![feature(core_intrinsics)]
#![allow(internal_features)]
//! A copy of one byte of a pointer onto itself (the intrinsic `copy` with the same source and
//! destination) changes no byte and no provenance: the pointer keeps its tag.
#[kani::proof]
fn ok_copy_pointer_byte_onto_itself() {
    let mut x = 7u32;
    let mut s: *mut u32 = &mut x;
    let b = (&raw mut s).cast::<u8>();
    unsafe {
        std::intrinsics::copy(b.wrapping_add(3), b.wrapping_add(3), 1);
        *s = 8;
    }
    assert!(x == 8);
}
