// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A by-value `bool` argument made from the byte 2, which the body reads as a byte and branches on: the stub checks the
//! argument's value and stays GATED. Miri: UB (at the transmute).

#![allow(unused)]

#[cfg_attr(kani, kani::footprint(rd(q)))]
unsafe fn g(v: bool, q: *mut u8) -> u8 {
    if unsafe { *(&raw const v as *const u8) } == 2 {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let mut b: u8 = kani::any();
    let _ = unsafe { g(kani::any(), &raw mut b) };
}

fn caller_body() {
    let v: bool = unsafe { std::mem::transmute::<u8, bool>(2) };
    let mut y: u8 = 0;
    let py = &raw mut y;
    let s = unsafe { &*py };
    let _ = unsafe { g(v, py) };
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
