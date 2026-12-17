// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_split_write --cbmc-args --object-bits 12

//! With the kept pointer declared Disabled at `s1`'s byte, the generated proof passes. The kept
//! pointer has a node at every byte of its allocation, and the write through `s2` disables it
//! wherever they meet: the buffer of two bytes leaves no byte outside `s1`, and the precondition
//! excludes the kept pointer's own byte, which only `as Disabled` would declare.

#[kani::footprint(rd(s1.bytes[1..2]), wr(s2), returns(keep_mut(s1) where s1.bytes[0..1] as Disabled))]
#[kani::requires(s2 != (s1 as *mut u8).wrapping_add(1))]
#[kani::modifies(s2)]
#[kani::ensures(|k: &*mut u8| *k == (s1 as *mut u8).wrapping_add(1))]
unsafe fn split_write(s1: *mut [u8; 2], s2: *mut u8) -> *mut u8 {
    let k = unsafe { &mut (*s1)[1] } as *mut u8;
    unsafe { *s2 = 1 };
    k
}

#[kani::proof_for_contract(split_write)]
#[kani::pointer_harness(2)]
fn check_split_write() {
    let mut a: [u8; 2] = kani::any();
    let mut b: u8 = kani::any();
    let _ = unsafe { split_write(&raw mut a, &raw mut b) };
}
