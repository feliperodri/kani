// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint proof whose body only creates a reference to a promoted constant, which is a read
//! of read-only memory: the proof verifies (Miri: no UB).

#![allow(invalid_reference_casting, static_mut_refs, unused, clippy::all)]

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn body(p: *const i32) -> i32 {
    let r: &i32 = &4;
    let _ = r as *const i32;
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(body)]
fn check_body() {
    let a: i32 = kani::any();
    let _ = unsafe { body(&raw const a) };
}

fn main() {
    let a = 3i32;
    let _ = unsafe { body(&raw const a) };
}
