// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `ungated_empty_slice_proof_not_tight_stays_gated`, with a reference to `()` (GATED). Miri:
//! the offset is out of bounds, undefined behavior.

#[cfg_attr(kani, kani::footprint(rd(z)))]
fn before(z: &()) -> usize {
    let _p = unsafe { (z as *const () as *const u8).sub(1) };
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(before)]
#[kani::pointer_harness(4)]
fn check_before() {
    let arr: [u8; 2] = kani::any();
    let z: &() = unsafe { &*(arr.as_ptr().add(1) as *const ()) };
    let _ = before(z);
}

#[repr(C)]
struct S {
    z: (),
    a: u8,
}

fn caller_body() {
    let s = S { z: (), a: 7 };
    let _ = before(&s.z);
    let _ = s.a;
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
