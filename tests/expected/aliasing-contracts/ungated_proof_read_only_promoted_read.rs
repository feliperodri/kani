// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the generated pointer harness of a footprint whose body reads a promoted
//! constant, which no footprint item can name: no caller can have written read-only memory, and
//! every read of it is allowed, so the proof verifies (Miri: no UB).

#![allow(invalid_reference_casting, clippy::all)]

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn body(p: *const i32) -> i32 {
    unsafe { *p }.wrapping_add(unsafe { *(&4 as *const i32) })
}

#[cfg(kani)]
#[kani::proof_for_contract(body)]
#[kani::pointer_harness(4)]
fn check_body() {
    let a: i32 = kani::any();
    let _ = unsafe { body(&raw const a) };
}

fn main() {
    let a = 3i32;
    let _ = unsafe { body(&raw const a) };
}
