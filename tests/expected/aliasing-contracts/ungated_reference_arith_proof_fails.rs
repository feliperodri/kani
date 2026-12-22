// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `ungated_reference_arith_stays_gated`, with the proof's reference to a lone byte, the
//! allocation that a caller's may be: the proof finds the offset out of bounds and fails, and the
//! caller, which relies on it, is GATED (Miri: undefined behavior in the caller's call).

#[kani::footprint(rd(r))]
unsafe fn second(r: &u8) -> u8 {
    let p = r as *const u8;
    let _q = unsafe { p.add(2) };
    *r
}

#[kani::proof_for_contract(second)]
#[kani::pointer_harness(2)]
fn check_second() {
    let b: u8 = kani::any();
    let _ = unsafe { second(&b) };
}

#[kani::proof]
#[kani::stub_verified(second)]
fn caller() {
    let x = 7u8;
    let _v = unsafe { second(&x) };
}
