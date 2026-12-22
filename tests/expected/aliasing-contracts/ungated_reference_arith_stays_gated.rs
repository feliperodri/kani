// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The function computes a pointer two bytes past its reference's pointee, which needs the
//! allocation to go on past it. The proof passes the first byte of a four-byte array, where the
//! offset is in bounds; the caller passes a lone byte, where it is undefined behavior (Miri). No
//! call of the proof had an allocation that ends where the reference's pointee does: GATED.

#[kani::footprint(rd(r))]
unsafe fn second(r: &u8) -> u8 {
    let p = r as *const u8;
    let _q = unsafe { p.add(2) };
    *r
}

#[kani::proof_for_contract(second)]
#[kani::pointer_harness(2)]
fn check_second() {
    let b: [u8; 4] = kani::any();
    let _ = unsafe { second(&b[0]) };
}

#[kani::proof]
#[kani::stub_verified(second)]
fn caller() {
    let x = 7u8;
    let _v = unsafe { second(&x) };
}
