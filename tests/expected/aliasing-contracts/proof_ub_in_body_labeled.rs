// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z unstable-options --harness check_write_through_stale --cbmc-args --object-bits 12

//! Undefined behavior in the body of the function whose footprint the harness proves (Miri: UB,
//! for this harness's caller too). The proof computes it from the state of any caller that the
//! footprint allows, which Kani's proof does not cover for reports: the message carries the proof's
//! label, and the check without it passes.

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn write_through_stale(p: *mut u8) {
    let r = unsafe { &mut *p };
    unsafe { *p = 1 };
    *r = 2;
}

#[kani::proof_for_contract(write_through_stale)]
fn check_write_through_stale() {
    let mut a: u8 = 0;
    unsafe { write_through_stale(&raw mut a) };
}
