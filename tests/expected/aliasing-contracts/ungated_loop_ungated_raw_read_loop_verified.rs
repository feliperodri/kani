// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the proof of a footprint (`rd(x)`) whose function reads through a raw
//! pointer argument in a loop with a contract verifies: the loop's head reads the argument's
//! pointer through the modifies wrapper's capture of it, and the loop's only uses of the pointer
//! access its pointee, so the root counts only there, wherever else in the buffer the most general
//! caller's pointers are. The caller writes through a mutable reference to the other byte of the
//! buffer after the call, and both harnesses verify (Miri: no undefined behavior).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(x))]
unsafe fn sum2(x: *const u8) -> u8 {
    let mut i: u8 = 0;
    let mut s: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        s = s.wrapping_add(unsafe { *x });
        i += 1;
    }
    s
}

#[kani::proof_for_contract(sum2)]
#[kani::pointer_harness(1)]
fn check_sum2() {
    let b: u8 = kani::any();
    unsafe { sum2(&raw const b) };
}

#[kani::proof]
#[kani::stub_verified(sum2)]
fn caller() {
    let mut a = [1u8, 2u8];
    let p = &raw mut a as *mut u8;
    let r = unsafe { &mut *p.add(1) };
    *r = 1;
    let _s = unsafe { sum2(p) };
    *r = 5;
}
