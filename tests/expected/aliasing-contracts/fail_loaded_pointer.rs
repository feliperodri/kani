// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A pointer loaded from memory that existed when the function was called has unknown bits in the
//! proof, so the access through it fails as undecided.

#[kani::footprint(rd(pp))]
#[kani::requires(true)]
unsafe fn read_through(pp: *const *const u8) -> u8 {
    unsafe { **pp }
}

#[kani::proof_for_contract(read_through)]
fn check_read_through() {
    let x: u8 = kani::any();
    let p = &x as *const u8;
    unsafe { read_through(&p) };
}
