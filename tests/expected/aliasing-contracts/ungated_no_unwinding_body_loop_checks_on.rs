// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --default-unwind 2 --cbmc-args --object-bits 12

//! `ungated_no_unwinding_body_loop` with unwinding checks on: the proof fails on the unwinding
//! assertion of the body's loop, so its caller is GATED on a proof that did not verify (Miri: UB in
//! `main`).

#![allow(unused)]
#[cfg_attr(kani, kani::footprint(wr(p), wr(q)))]
#[cfg_attr(kani, kani::modifies(q))]
unsafe fn f(p: *mut u8, q: *mut u8) {
    let mut i = 0u32;
    while unsafe { *p } != 0 && i < 1000 {
        i += 1;
    }
    if unsafe { *p } != 0 {
        let x = unsafe { &mut *q };
        unsafe { *q = 1 };
        *x = 2;
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { f(&raw mut a, &raw mut b) };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut a: u8 = 5;
    let mut b: u8 = 0;
    unsafe { f(&raw mut a, &raw mut b) };
}

fn main() {
    let mut a = 5u8;
    let mut b = 0u8;
    unsafe { f(&raw mut a, &raw mut b) };
}
