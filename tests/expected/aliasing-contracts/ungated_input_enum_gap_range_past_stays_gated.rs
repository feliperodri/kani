// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A footprint range `rd(r[0..2])` over an enum with a gap, whose element 1 holds a byte between the discriminants: the
//! range's elements count as values the checks cannot tell, and the stub stays GATED. Miri: UB.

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

#[cfg_attr(kani, kani::footprint(rd(r[0..2]), rd(q)))]
unsafe fn g(r: &E, q: *mut u8) -> u8 {
    if unsafe { (r as *const _ as *const u8).add(1).read() } == 1 {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(4)]
fn check_g() {
    let a: [E; 2] = kani::any();
    let mut b: u8 = kani::any();
    let _ = unsafe { g(unsafe { &*(&raw const a as *const E) }, &raw mut b) };
}

fn caller_body() {
    let x: [u8; 2] = [0, 1];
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
