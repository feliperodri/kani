// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A null raw pointer whose pointee (`[bool; 8]`) does not fit in the generated harness's window of 4, which the
//! caller passes with `n = 0`, where the footprint reads nothing through it: the stub's check of the pointee's value
//! reads no bytes from it (no failed pointer check there), the placement counts as unknown, and the stub stays GATED.
//! Miri: no UB.

#![allow(unused)]

#[cfg_attr(kani, kani::footprint(if n > 0 { rd(p) }))]
unsafe fn g(p: *const [bool; 8], n: usize) -> u8 {
    if n > 0 { unsafe { (*p)[0] as u8 } } else { 0 }
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(4)]
fn check_g() {
    let a: [bool; 8] = kani::any();
    let n: usize = kani::any();
    let _ = unsafe { g(&raw const a, n) };
}

fn caller_body() {
    let _ = unsafe { g(core::ptr::null(), 0) };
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
