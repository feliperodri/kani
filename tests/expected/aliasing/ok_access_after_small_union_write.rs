// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A reference stored in memory, then a 1,024-byte `MaybeUninit` (a union) written once, then a
//! write through the reference read back. An object that starts with a union of at most 1 KiB
//! keeps its per-object epoch, which forgets only the tags stored in the object written, so the
//! reference read back keeps its tag and the proof verifies.

use std::mem::MaybeUninit;

const N: usize = 1_024;

#[kani::proof]
fn check_access_after_small_union_write() {
    let mut x = 0u32;
    let mut slot: MaybeUninit<&mut u32> = MaybeUninit::uninit();
    let p: *mut &mut u32 = slot.as_mut_ptr();
    unsafe { p.write(&mut x) };
    let buffer: MaybeUninit<[u8; N]> = MaybeUninit::uninit();
    let _q: *const [u8; N] = buffer.as_ptr();
    let r: &mut u32 = unsafe { p.read() };
    *r = 5;
    assert!(x == 5);
}
