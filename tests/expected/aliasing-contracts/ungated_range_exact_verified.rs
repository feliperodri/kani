// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of `ungated_fail_range_past_end`: the caller passes the first of exactly two bytes,
//! so the range ends where the allocation does (Miri: no undefined behavior). The generated pointer
//! harness runs such an allocation (its window at the end of its buffer): VERIFIED.

#[kani::footprint(rd(p.bytes[0..2]))]
unsafe fn read2(p: *const u8) -> u16 {
    unsafe { std::ptr::read_unaligned(p as *const u16) }
}

#[kani::proof_for_contract(read2)]
#[kani::pointer_harness(2)]
fn check_read2() {
    let b: [u8; 2] = kani::any();
    let _ = unsafe { read2(b.as_ptr()) };
}

#[kani::proof]
#[kani::stub_verified(read2)]
fn caller() {
    let bytes = [7u8, 8u8];
    let _v = unsafe { read2(bytes.as_ptr()) };
}
