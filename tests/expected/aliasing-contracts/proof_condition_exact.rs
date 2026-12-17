// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The condition makes the footprint exact: the cover of a coarser footprint is unsatisfiable.

#[kani::footprint(wr(c), if b { rd(q) })]
#[kani::modifies(c)]
unsafe fn maybe_read(c: *mut u8, q: *const u8, b: bool) -> u8 {
    unsafe { *c = 1 };
    if b { unsafe { *q } } else { 0 }
}

#[kani::proof_for_contract(maybe_read)]
fn check_exact() {
    let mut a: u8 = kani::any();
    let y: u8 = kani::any();
    unsafe { maybe_read(&raw mut a, &y as *const u8, kani::any()) };
}
