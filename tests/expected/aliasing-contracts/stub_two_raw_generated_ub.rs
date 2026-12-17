// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The read through the parent after the write through the child freezes the child: the caller's
//! write after the call is undefined behavior.

#[kani::footprint(wr(c), rd(q))]
#[kani::modifies(c)]
unsafe fn write_then_read2(c: *mut u8, q: *const u8) -> u8 {
    unsafe { *c = 1 };
    unsafe { *q }
}

#[kani::proof_for_contract(write_then_read2)]
#[kani::pointer_harness(2)]
fn check_write_then_read2() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { write_then_read2(&raw mut a, &b as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(write_then_read2)]
fn child_and_parent() {
    let mut x = 0u8;
    let q = &raw mut x;
    let c = unsafe { &mut *q } as *mut u8;
    unsafe { write_then_read2(c, q) };
    unsafe { *c = 2 };
}
