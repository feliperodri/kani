// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A reference stored in memory, then a 100,000-byte `MaybeUninit` (a union) written, then a
//! write through the reference read back. An object that starts with a union that large forgets
//! every stored tag where its epoch would change: CBMC keeps its shadow memory as a value of the
//! union's type, and setting the epoch rewrites the whole union, which does not finish for a few
//! such writes. So the reference read back has an unknown tag, and the last write fails as
//! unsupported, in seconds.

use std::mem::MaybeUninit;

const N: usize = 100_000;

#[kani::proof]
fn unsupported_access_after_large_write() {
    let mut x = 0u32;
    let mut slot: MaybeUninit<&mut u32> = MaybeUninit::uninit();
    let p: *mut &mut u32 = slot.as_mut_ptr();
    unsafe { p.write(&mut x) };
    let buffer: MaybeUninit<[u8; N]> = MaybeUninit::uninit();
    let _q: *const [u8; N] = buffer.as_ptr();
    let r: &mut u32 = unsafe { p.read() };
    *r = 5;
}
