// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The twin of `ungated_input_invalid_bytes_field_range_stays_gated` whose caller passes `[0, 1]`:
//! both elements of the range hold `bool` values, and the call verifies. Miri: no undefined
//! behavior.

#![allow(unused)]

#[derive(Clone, Copy)]
pub struct S {
    pub p: *const bool,
}

#[cfg_attr(kani, kani::footprint(rd(s.p[0..2]), rd(q)))]
unsafe fn g(s: S, q: *mut u8) -> u8 {
    if unsafe { (s.p as *const u8).add(1).read() } == 2 {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(4)]
fn check_g() {
    let a: [bool; 2] = kani::any();
    let mut b: u8 = kani::any();
    let _ = unsafe { g(S { p: &raw const a as *const bool }, &raw mut b) };
}

fn caller_body() {
    let x: [u8; 2] = [0, 1];
    let mut y: u8 = 0;
    let py = &raw mut y;
    let s = unsafe { &*py };
    let _ = unsafe { g(S { p: &raw const x as *const bool }, py) };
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
