// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A write range past the end: `zero2(p: *mut u16)` writes a `u16` at `p`, footprint
//! `wr(p.bytes[0..2])`, and the caller passes a one-byte array (Miri: an out-of-bounds write). The
//! stub's range check fails.

#[kani::footprint(wr(p.bytes[0..2]))]
#[kani::modifies(p)]
unsafe fn zero2(p: *mut u16) {
    unsafe { std::ptr::write_unaligned(p, 0) }
}

#[kani::proof_for_contract(zero2)]
#[kani::pointer_harness(2)]
fn check_zero2() {
    let mut b: [u8; 2] = kani::any();
    unsafe { zero2(b.as_mut_ptr() as *mut u16) };
}

#[kani::proof]
#[kani::stub_verified(zero2)]
fn caller() {
    let mut bytes = [7u8];
    unsafe { zero2(bytes.as_mut_ptr() as *mut u16) };
}
