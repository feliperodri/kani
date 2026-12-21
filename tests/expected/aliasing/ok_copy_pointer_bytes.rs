// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
#![feature(core_intrinsics)]
#![allow(internal_features)]
//! A copy of the 8 bytes of a pointer (the intrinsic `copy_nonoverlapping` of 8 `u8`s) keeps its
//! provenance, as Miri keeps it byte by byte: the copy accesses the pointee through the pointer's
//! tag.
use std::ptr;

#[kani::proof]
fn ok_copy_pointer_bytes() {
    let mut x = 7u32;
    let p: *mut u32 = &mut x;
    let mut s: *mut u32 = ptr::null_mut();
    unsafe {
        std::intrinsics::copy_nonoverlapping(
            (&raw const p).cast::<u8>(),
            (&raw mut s).cast::<u8>(),
            8,
        );
        *s = 8;
        assert!(*p == 8);
    }
}
