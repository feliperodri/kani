// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! Two arguments in one allocation, and no generated pointer harness: the stub soundness proof does
//! not cover the placement yet, so the run stays GATED. (The proof of `read_shared` only calls it
//! with both arguments in one allocation, so the record of the ungated mode would not accept it
//! either: see `ungated_aliased_only_proof`.)

#[kani::footprint(wr(q), rd(s))]
#[kani::modifies(q)]
unsafe fn write_shared(s: &u8, q: *mut u8) -> u8 {
    unsafe { *q = 3 };
    *s
}

#[kani::proof_for_contract(write_shared)]
fn check_write_shared() {
    let a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { write_shared(&a, &raw mut b) };
}

#[kani::footprint(rd(q), rd(s))]
#[kani::requires(true)]
unsafe fn read_shared(s: &u8, q: *const u8) -> u8 {
    let v = unsafe { *q };
    v.wrapping_add(*s)
}

#[kani::proof_for_contract(read_shared)]
fn check_read_shared() {
    let a: u8 = kani::any();
    let p = &a as *const u8;
    unsafe { read_shared(&*p, p) };
}

#[kani::proof]
#[kani::stub_verified(read_shared)]
fn aliased_read() {
    let x = 4u8;
    let p = &x as *const u8;
    let _v = unsafe { read_shared(&*p, p) };
}
