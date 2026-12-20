// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A reference read from a promoted constant (`&&7`) and copied into a local is retagged with read
//! permission only: writing through a pointer cast from it is undefined behavior (Miri reports
//! first that the memory is read-only). The copy's retag needs the tag the reference has in the
//! constant's memory, the root tag of the literal's allocation.
#![allow(invalid_reference_casting)]
#[inline(never)]
fn write_through(x: &&i32) {
    let r: &i32 = *x;
    let p = r as *const i32 as *mut i32;
    unsafe { *p = 1 };
}

#[kani::proof]
fn ub_promoted_ref_write() {
    write_through(&&7);
}
