// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The twin of `ungated_input_niche_untagged_middle_stays_gated` over the byte 4, a value: the stub still stays GATED,
//! as the checks cannot tell the enum's values. Miri: no UB.

#![allow(unused, invalid_value, dead_code)]

#[derive(Clone, Copy)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
enum E {
    A,
    B(bool),
    C,
}

#[cfg_attr(kani, kani::footprint(rd(r), rd(q)))]
unsafe fn g(r: &E, q: *mut u8) -> u8 {
    if unsafe { (r as *const _ as *const u8).add(0).read() } == 3 {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(16)]
fn check_g() {
    let a: E = kani::any();
    let mut b: u8 = kani::any();
    let _ = unsafe { g(&a, &raw mut b) };
}

fn caller_body() {
    let x: [u8; 1] = [4];
    let r: &E = unsafe { &*(&raw const x as *const E) };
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
