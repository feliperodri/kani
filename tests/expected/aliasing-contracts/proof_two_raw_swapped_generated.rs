// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The swapped footprint is wrong where the pointers meet, which the generated pointer harness
//! builds: the proof fails.

#[kani::footprint(rd(q), wr(c))]
#[kani::modifies(c)]
unsafe fn write_then_read2(c: *mut u8, q: *const u8) -> u8 {
    unsafe { *c = 1 };
    unsafe { *q }
}

#[kani::proof_for_contract(write_then_read2)]
#[kani::pointer_harness(2)]
fn check_swapped() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { write_then_read2(&raw mut a, &b as *const u8) };
}
