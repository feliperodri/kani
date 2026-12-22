// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z mem-predicates -Z unstable-options --cbmc-args --object-bits 12

//! The precondition asks whether the byte after the reference's pointee can be read, and the
//! body computes a pointer three bytes past the pointee when it can. The proof's reference is to
//! a lone byte, so the precondition cuts every execution that computes the pointer; the caller's
//! reference is to the first of two bytes, where the precondition holds and the offset is
//! undefined behavior (Miri). The proof's memory predicate asked about memory outside an
//! allocation, so the record counts the proof for no call: GATED.

#[kani::requires(v == 0 || kani::mem::can_dereference((r as *const u8).wrapping_add(1)))]
#[kani::footprint(rd(r))]
unsafe fn third(r: &u8, v: u8) -> u8 {
    if v == 1 {
        let _q = unsafe { (r as *const u8).add(3) };
    }
    *r
}

#[kani::proof_for_contract(third)]
#[kani::pointer_harness(1)]
fn check_third() {
    let b: u8 = kani::any();
    let _ = unsafe { third(&b, kani::any()) };
}

#[kani::proof]
#[kani::stub_verified(third)]
fn caller() {
    let bytes = [7u8, 8u8];
    let _v = unsafe { third(&bytes[0], 1) };
}
