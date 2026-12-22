// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of `ungated_fail_pointee_larger`: the caller passes four bytes (Miri: no undefined
//! behavior): VERIFIED.

#[kani::footprint(rd(p))]
unsafe fn read4(p: *const u32) -> u32 {
    unsafe { std::ptr::read_unaligned(p) }
}

#[kani::proof_for_contract(read4)]
#[kani::pointer_harness(4)]
fn check_read4() {
    let b: u32 = kani::any();
    let _ = unsafe { read4(&raw const b) };
}

#[kani::proof]
#[kani::stub_verified(read4)]
fn caller() {
    let bytes = [7u8, 8u8, 9u8, 10u8];
    let _v = unsafe { read4(bytes.as_ptr() as *const u32) };
}
