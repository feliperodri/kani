// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Dropping the second read is wrong where the pointers meet.

#[kani::footprint(rd(p), wr(q))]
#[kani::modifies(q)]
unsafe fn reread(p: *const u8, q: *mut u8) -> u8 {
    let a = unsafe { *p };
    unsafe { *q = a };
    unsafe { *p }
}

#[kani::proof_for_contract(reread)]
#[kani::pointer_harness(1)]
fn check_reread() {
    let a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { reread(&a as *const u8, &raw mut b) };
}
