// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The generated pointer harness generates the raw pointers and keeps the harness's shared
//! reference, which its protector covers: the proof verifies, and the stub of two raw pointers that
//! meet does not fail closed, since the generated pointer harness checks that placement.

#[kani::footprint(rd(r), rd(b), wr(a))]
#[kani::modifies(a)]
unsafe fn sum_into(r: &u8, a: *mut u8, b: *const u8) {
    let v = (*r).wrapping_add(unsafe { *b });
    unsafe { *a = v };
}

#[kani::proof_for_contract(sum_into)]
#[kani::pointer_harness(2)]
fn check_sum_into() {
    let x: u8 = kani::any();
    let mut y: u8 = kani::any();
    let z: u8 = kani::any();
    unsafe { sum_into(&x, &raw mut y, &z as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(sum_into)]
fn same_destination() {
    let x = 1u8;
    let mut y = 2u8;
    let p = &raw mut y;
    unsafe { sum_into(&x, p, p as *const u8) };
}
