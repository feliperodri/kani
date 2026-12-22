// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `ungated_empty_slice_proof_not_tight_stays_gated`, with the caller's empty slice made by
//! `slice::from_raw_parts` at the start of its array rather than by a range index: an empty pointee
//! is never tight, so the record does not count the separate case (GATED). Miri: the offset is out
//! of bounds, undefined behavior.

#[cfg_attr(kani, kani::footprint(rd(s)))]
fn before(s: &[u8]) -> usize {
    let _p = unsafe { s.as_ptr().sub(1) };
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(before)]
#[kani::pointer_harness(4)]
fn check_before() {
    let arr: [u8; 2] = kani::any();
    let _ = before(&arr[1..1]);
}

fn caller_body() {
    let arr = [7u8; 2];
    let _ = before(unsafe { core::slice::from_raw_parts(arr.as_ptr(), 0) });
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(before)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
