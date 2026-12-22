// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A footprint range past the end of the caller's allocation: `read2(p)` reads a `u16` at
//! `p`, footprint `rd(p.bytes[0..2])`, and the caller passes the only byte of `[7u8]` (Miri: an
//! out-of-bounds read). The stub checks each range against its source's allocation, as the
//! function's own access would be checked: the caller fails.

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
    let bytes = [7u8];
    let _v = unsafe { read2(bytes.as_ptr()) };
}
