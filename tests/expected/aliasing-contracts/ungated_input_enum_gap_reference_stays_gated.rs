// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A reference to `#[repr(u8)] enum E { A = 0, B = 2 }` over the byte 1, which the body reads through a cast pointer and
//! branches on. The valid-value predicate checks the discriminants' range, not their set, so such an enum counts as
//! a type the checks cannot tell, and the stub stays GATED. Miri: the read through the disabled reference is UB.

#![allow(unused, invalid_value, static_mut_refs, dead_code)]
use std::cell::{Cell, UnsafeCell};
use std::mem::{MaybeUninit, size_of};
use std::num::{NonZeroU8, NonZeroU16};
#[repr(u8)]
#[derive(Clone, Copy)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
enum E {
    A = 0,
    B = 2,
}

#[cfg_attr(kani, kani::footprint(rd(r), rd(q)))]
unsafe fn g(r: &E, q: *mut u8) -> u8 {
    if unsafe { (r as *const _ as *const u8).add(0).read() } == 1 {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(16)]
fn check_g() {
    let a: E = kani::any();
    let mut b: u8 = kani::any();
    let _ = unsafe { g(&a, &raw mut b) };
}

fn caller_body() {
    let x: u8 = 1;
    let r: &E = unsafe { &*(&raw const x as *const E) };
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
