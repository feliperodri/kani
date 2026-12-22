// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The pointee itself past the end: `read_pair(p: *const [u8; 2])` reads its pointee, footprint
//! `rd(p)`, and the caller passes the last byte of a two-byte array (Miri: an out-of-bounds read).
//! The stub's range check fails.

#[kani::footprint(rd(p))]
unsafe fn read_pair(p: *const [u8; 2]) -> u8 {
    let pair = unsafe { std::ptr::read(p) };
    pair[0] ^ pair[1]
}

#[kani::proof_for_contract(read_pair)]
#[kani::pointer_harness(2)]
fn check_read_pair() {
    let b: [u8; 2] = kani::any();
    let _ = unsafe { read_pair(&raw const b) };
}

#[kani::proof]
#[kani::stub_verified(read_pair)]
fn caller() {
    let bytes = [7u8, 8u8];
    let p = unsafe { bytes.as_ptr().add(1) } as *const [u8; 2];
    let _v = unsafe { read_pair(p) };
}
