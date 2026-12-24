// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Reads a `u32` through a misaligned pointer into a local buffer (undefined behavior).

#[repr(C, align(4))]
struct Buf([u8; 8]);

pub fn misaligned() -> u8 {
    let b = Buf([0; 8]);
    let q = (&raw const b.0).cast::<u8>().wrapping_add(1).cast::<u32>();
    unsafe { *q as u8 }
}
