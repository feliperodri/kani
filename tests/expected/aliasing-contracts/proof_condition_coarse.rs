// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A coarser footprint (an unconditional read) is provable, since the proof checks refinement; the
//! cover reports that it is not exact.

#[kani::footprint(wr(c), rd(q))]
#[kani::modifies(c)]
unsafe fn maybe_read_coarse(c: *mut u8, q: *const u8, b: bool) -> u8 {
    unsafe { *c = 1 };
    if b { unsafe { *q } } else { 0 }
}

#[kani::proof_for_contract(maybe_read_coarse)]
fn check_coarse() {
    let mut a: u8 = kani::any();
    let y: u8 = kani::any();
    unsafe { maybe_read_coarse(&raw mut a, &y as *const u8, kani::any()) };
}
