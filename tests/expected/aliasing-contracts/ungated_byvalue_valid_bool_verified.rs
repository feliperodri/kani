// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The twin of `ungated_byvalue_invalid_bool_stays_gated` with a valid `bool`: the call verifies. Miri: no UB.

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
    let v: bool = unsafe { std::mem::transmute::<u8, bool>(1) };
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
