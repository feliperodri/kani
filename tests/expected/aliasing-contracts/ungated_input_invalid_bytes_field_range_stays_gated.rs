// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A raw pointer field of a by-value argument (`s.p: *const bool`) whose footprint item names two
//! elements (`rd(s.p[0..2])`): the generated pointer harness does not place a field, so the proof
//! covers the range with the harness's `[bool; 2]` of `kani::any()` values only. The caller's second
//! byte is 2, which the body reads through a cast pointer and branches on: the stub stays GATED.
//! Miri: the read through the disabled reference is undefined behavior.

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
    let x: [u8; 2] = [0, 2];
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
