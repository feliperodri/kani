// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A footprint range `rd(r[0..2])` over `Option<Option<bool>>`, past the reference's pointee, whose element 1 holds the
//! byte 3, which the body branches on: the predicate checks the element at its offset and rejects the byte, so the stub
//! stays GATED. Miri: UB (the read through the reference that the write disables).

#![allow(unused, invalid_value, dead_code)]

#[cfg_attr(kani, kani::footprint(rd(r[0..2]), rd(q)))]
unsafe fn g(r: &Option<Option<bool>>, q: *mut u8) -> u8 {
    if unsafe { (r as *const _ as *const u8).add(1).read() } == 3 {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(4)]
fn check_g() {
    let a: [Option<Option<bool>>; 2] = kani::any();
    let mut b: u8 = kani::any();
    let _ = unsafe { g(unsafe { &*(&raw const a as *const Option<Option<bool>>) }, &raw mut b) };
}

fn caller_body() {
    let x: [u8; 2] = [0, 3];
    let r: &Option<Option<bool>> = unsafe { &*(&raw const x as *const Option<Option<bool>>) };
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
