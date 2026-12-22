// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of `ungated_arith_past_pointee_proof_fails`: `first(p)` computes the one-past-the-end
//! pointer of its one-byte pointee, which is in bounds in every allocation of the pointee (Miri: no
//! undefined behavior with a one-byte array): VERIFIED.

#[kani::footprint(rd(p))]
unsafe fn first(p: *const u8) -> u8 {
    let _end = unsafe { p.add(1) };
    unsafe { *p }
}

#[kani::proof_for_contract(first)]
#[kani::pointer_harness(2)]
fn check_first() {
    let b: u8 = kani::any();
    let _ = unsafe { first(&raw const b) };
}

#[kani::proof]
#[kani::stub_verified(first)]
fn caller() {
    let bytes = [7u8];
    let _v = unsafe { first(bytes.as_ptr()) };
}
