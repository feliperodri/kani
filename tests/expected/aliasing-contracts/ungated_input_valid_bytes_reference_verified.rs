// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! Control: the same reference argument over valid `bool`s. The stub's entry check passes, and
//! the stub's gate passes (VERIFIED). Miri: no undefined behavior.

#![allow(unused)]

#[cfg_attr(kani, kani::footprint(rd(r), rd(q)))]
unsafe fn g(r: &[bool; 2], q: *mut u8) -> u8 {
    if unsafe { (r as *const [bool; 2] as *const u8).read() } == 2 {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(16)]
fn check_g() {
    let a: [bool; 2] = kani::any();
    let mut b: u8 = kani::any();
    let _ = unsafe { g(&a, &raw mut b) };
}

fn caller_body() {
    let x: [u8; 2] = [1; 2];
    let r: &[bool; 2] = unsafe { &*(&raw const x as *const [bool; 2]) };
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
