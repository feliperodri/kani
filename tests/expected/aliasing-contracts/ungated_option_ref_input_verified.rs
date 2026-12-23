// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of `ungated_option_ref_uninhabited_input_stays_gated`: with `[Option<&u8>; 0]`, every
//! byte pattern of the input is a value, the gate asks no check of it, and the caller verifies
//! (Miri: no UB).

pub enum Void {}

#[cfg_attr(kani, kani::footprint(rd(q)))]
unsafe fn g(x: [Option<&u8>; 0], q: *mut u8) -> u8 {
    let _ = x;
    unsafe { *q }
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(16)]
fn check_g() {
    let mut b: u8 = kani::any();
    let _ = unsafe { g([], &raw mut b) };
}

fn caller_body() {
    let mut y: u8 = 0;
    let py = &raw mut y;
    let s = unsafe { &*py };
    let _ = unsafe { g([], py) };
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
