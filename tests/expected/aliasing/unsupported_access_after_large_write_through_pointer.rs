// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! As `unsupported_access_after_large_write`, with a 2,048-byte `MaybeUninit` written through a
//! pointer to the array inside it: the object written still starts with a large union, which the
//! checks know from where its storage started, so every stored tag is forgotten, and the write
//! through the reference read back fails as unsupported in seconds. Setting the object's epoch
//! instead, a second time after its storage started, takes 13 minutes.

use std::mem::MaybeUninit;

const N: usize = 2_048;

#[kani::proof]
fn unsupported_access_after_large_write_through_pointer() {
    let mut x = 0u32;
    let mut slot: MaybeUninit<&mut u32> = MaybeUninit::uninit();
    let p: *mut &mut u32 = slot.as_mut_ptr();
    unsafe { p.write(&mut x) };
    let mut buffer: MaybeUninit<[u8; N]> = MaybeUninit::uninit();
    unsafe { buffer.as_mut_ptr().write([3u8; N]) };
    let r: &mut u32 = unsafe { p.read() };
    *r = 5;
}
