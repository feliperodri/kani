// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
#![feature(core_intrinsics)]
#![allow(internal_features)]
//! `ok_copy_pointer_bytes` with the copied pointer's tag disabled before its use: a write through
//! its parent is a foreign write to the mutable reference it was made from, so the write through
//! the copy is undefined behavior.
use std::ptr;

#[kani::proof]
fn ub_copy_pointer_bytes_stale() {
    let mut x = 7u32;
    let base = &raw mut x;
    let p: *mut u32 = unsafe { &mut *base };
    let mut s: *mut u32 = ptr::null_mut();
    unsafe {
        std::intrinsics::copy_nonoverlapping(
            (&raw const p).cast::<u8>(),
            (&raw mut s).cast::<u8>(),
            8,
        );
        *base = 1;
        *s = 2;
    }
}
