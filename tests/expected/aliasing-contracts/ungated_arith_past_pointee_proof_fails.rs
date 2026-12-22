// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! Pointer arithmetic past the pointee, without an access there: `first(p)` computes `p.add(3)`
//! and reads `*p` (footprint `rd(p)`). The harness's own buffer has eight bytes, where the offset
//! is in bounds, and the caller passes a two-byte array, where it is not (Miri: out-of-bounds
//! pointer arithmetic). The generated pointer harness also runs an allocation that ends right after
//! the pointee, where the offset fails: the proof fails, and the caller is GATED.

#[kani::footprint(rd(p))]
unsafe fn first(p: *const u8) -> u8 {
    let _end = unsafe { p.add(3) };
    unsafe { *p }
}

#[kani::proof_for_contract(first)]
#[kani::pointer_harness(2)]
fn check_first() {
    let b: [u8; 8] = kani::any();
    let _ = unsafe { first(b.as_ptr()) };
}

#[kani::proof]
#[kani::stub_verified(first)]
fn caller() {
    let bytes = [7u8, 8u8];
    let _v = unsafe { first(bytes.as_ptr()) };
}
