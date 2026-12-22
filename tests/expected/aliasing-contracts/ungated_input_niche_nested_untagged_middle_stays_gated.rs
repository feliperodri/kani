// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A reference to `Option<E>` with `enum E { A, B(bool), C }` (values 0, 1, 2, 4 and 255) over the byte 3: `E` is a
//! payload the checks cannot tell, so neither is `Option<E>`, and the stub stays GATED. Miri: UB (the read through the
//! reference that the write disables).

#![allow(unused, invalid_value, dead_code)]

#[derive(Clone, Copy)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
enum E {
    A,
    B(bool),
    C,
}

#[cfg_attr(kani, kani::footprint(rd(r), rd(q)))]
unsafe fn g(r: &Option<E>, q: *mut u8) -> u8 {
    if unsafe { (r as *const _ as *const u8).add(0).read() } == 3 {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(16)]
fn check_g() {
    let a: Option<E> = kani::any();
    let mut b: u8 = kani::any();
    let _ = unsafe { g(&a, &raw mut b) };
}

fn caller_body() {
    let x: [u8; 1] = [3];
    let r: &Option<E> = unsafe { &*(&raw const x as *const Option<E>) };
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
