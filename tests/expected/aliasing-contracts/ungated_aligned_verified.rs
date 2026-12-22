// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of `ungated_unaligned_stays_gated`: the caller passes the second element of a
//! `[u16; 2]`, whose allocation ends where its pointee does (Miri: no undefined behavior): VERIFIED.

#[kani::footprint(rd(p))]
unsafe fn read(p: *const u16) -> u16 {
    unsafe { *p }
}

#[kani::proof_for_contract(read)]
#[kani::pointer_harness(2)]
fn check_read() {
    let b: u16 = kani::any();
    let _ = unsafe { read(&raw const b) };
}

#[kani::proof]
#[kani::stub_verified(read)]
fn caller() {
    let halves = [7u16, 8u16];
    let p = unsafe { halves.as_ptr().add(1) };
    let _v = unsafe { read(p) };
}
