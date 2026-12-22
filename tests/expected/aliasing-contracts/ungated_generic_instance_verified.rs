// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control: the proof returns from the instantiation that the stub replaces, with its pointer
//! argument alone in its allocation, so the caller verifies.

#[kani::footprint(rd(q))]
unsafe fn load<T: Copy>(q: *const T) -> T {
    unsafe { *q }
}

// One generated proof per instantiation: two calls in one harness share its buffer, and the
// second could not be checked against the harness's state after the first.
#[kani::proof_for_contract(load)]
#[kani::pointer_harness(1)]
fn check_load_u8() {
    let b8: u8 = kani::any();
    let _ = unsafe { load::<u8>(&b8) };
}

#[kani::proof_for_contract(load)]
#[kani::pointer_harness(2)]
fn check_load_u16() {
    let b16: u16 = kani::any();
    let _ = unsafe { load::<u16>(&b16) };
}

#[kani::proof]
#[kani::stub_verified(load)]
fn caller() {
    let y = 5u8;
    let _v = unsafe { load::<u8>(&y) };
}
