// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A reference stored in memory, a large write to another object that is a plain array, then a
//! write through the reference read back. The large write forgets only the tags stored in the
//! array it writes (its epoch), so the reference read back keeps its tag and both proofs verify:
//! one writes a 100,000-byte array in place, the other a 4,097-byte array through a raw pointer.

use std::mem::MaybeUninit;

#[kani::proof]
fn check_large_array_write_in_place() {
    let mut x = 0u32;
    let mut slot: MaybeUninit<&mut u32> = MaybeUninit::uninit();
    let ps: *mut &mut u32 = slot.as_mut_ptr();
    unsafe { ps.write(&mut x) };
    let buffer = [0u8; 100_000];
    let _q: *const [u8; 100_000] = &raw const buffer;
    let r: &mut u32 = unsafe { ps.read() };
    *r = 5;
    assert!(x == 5);
}

#[kani::proof]
fn check_large_array_write_through_pointer() {
    let mut x = 0u32;
    let mut slot: MaybeUninit<&mut u32> = MaybeUninit::uninit();
    let ps: *mut &mut u32 = slot.as_mut_ptr();
    unsafe { ps.write(&mut x) };
    let mut buffer = [0u8; 4097];
    let pb = &raw mut buffer;
    unsafe { *pb = [1u8; 4097] };
    let r: &mut u32 = unsafe { ps.read() };
    *r = 5;
    assert!(x == 5 && buffer[0] == 1);
}
