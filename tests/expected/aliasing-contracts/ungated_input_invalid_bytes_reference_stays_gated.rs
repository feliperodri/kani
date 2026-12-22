// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A reference argument over bytes that are no value of its type (`[2, 2]` behind a
//! `&[bool; 2]`), which Miri's default accepts: the body reads them through a cast pointer and,
//! where they are 2, writes outside its footprint. The proof's harness covers the reference's
//! pointee with `kani::any()` values only, so the stub's entry checks that the pointee holds a
//! value of its type, and here it does not: the stub stays GATED. Miri: the read through the
//! disabled reference is undefined behavior.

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
    let x: [u8; 2] = [2; 2];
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
