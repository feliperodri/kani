// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The offset of `ungated_arith_past_pointee_proof_fails` declared: the footprint `rd(p.bytes[0..4])`
//! says the function may need four bytes, which the proof assumes and the stub checks. A caller with
//! four bytes verifies (Miri: no undefined behavior).

#[kani::footprint(rd(p.bytes[0..4]))]
unsafe fn first(p: *const u8) -> u8 {
    let _end = unsafe { p.add(3) };
    unsafe { *p }
}

#[kani::proof_for_contract(first)]
#[kani::pointer_harness(4)]
fn check_first() {
    let b: [u8; 4] = kani::any();
    let _ = unsafe { first(b.as_ptr()) };
}

#[kani::proof]
#[kani::stub_verified(first)]
fn caller() {
    let bytes = [7u8, 8u8, 9u8, 10u8];
    let _v = unsafe { first(bytes.as_ptr()) };
}
