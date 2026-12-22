// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A reference to an array of two `Option<Option<bool>>`, whose second element holds the byte 3, which the body
//! branches on: the predicate checks the element at its offset and rejects the byte, so the stub stays GATED. Miri: UB
//! (the read through the reference that the write disables).

#![allow(unused, invalid_value, dead_code)]

#[cfg_attr(kani, kani::footprint(rd(r), rd(q)))]
unsafe fn g(r: &[Option<Option<bool>>; 2], q: *mut u8) -> u8 {
    if unsafe { (r as *const _ as *const u8).add(1).read() } == 3 {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(16)]
fn check_g() {
    let a: [Option<Option<bool>>; 2] = kani::any();
    let mut b: u8 = kani::any();
    let _ = unsafe { g(&a, &raw mut b) };
}

fn caller_body() {
    let x: [u8; 2] = [0, 3];
    let r: &[Option<Option<bool>>; 2] =
        unsafe { &*(&raw const x as *const [Option<Option<bool>>; 2]) };
    let mut y: u8 = 0;
    let py = &raw mut y;
    let s = unsafe { &*py };
    let _ = unsafe { g(r, py) };
    let _w = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(g)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
