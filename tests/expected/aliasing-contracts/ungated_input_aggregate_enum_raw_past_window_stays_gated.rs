// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A raw pointer `*const [E; 4]` past the window, for `#[repr(u8)] enum E { A(u8, u8), B(u8, u8) }` (an aggregate
//! layout), whose element holds the tag 7: GATED. Miri: UB.

#![allow(unused)]

#[derive(Clone, Copy)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
#[repr(u8)]
pub enum E {
    A(u8, u8),
    B(u8, u8),
}

#[cfg_attr(kani, kani::footprint(rd(p), rd(q)))]
unsafe fn g(p: *const [E; 4], q: *mut u8) -> u8 {
    if unsafe { (p as *const u8).add(6).read() } == 7 {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(4)]
fn check_g() {
    let a: [E; 4] = kani::any();
    let mut b: u8 = kani::any();
    let _ = unsafe { g(&raw const a, &raw mut b) };
}

fn caller_body() {
    let x: [u8; 12] = [0, 0, 0, 1, 0, 0, 7, 0, 0, 0, 0, 0];
    let mut y: u8 = 0;
    let py = &raw mut y;
    let s = unsafe { &*py };
    let _ = unsafe { g(&raw const x as *const [E; 4], py) };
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
