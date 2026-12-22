// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A function that returns a `bool` made from the byte 2: its footprint's proof checks that the result is a value of
//! its type and fails, so its stub stays GATED. Miri: UB.

#![allow(unused, invalid_value, static_mut_refs)]
use std::mem::{offset_of, size_of};
use std::num::{NonZeroU8, NonZeroU32};

const OFF: usize = 0;

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn g(p: *const u8) -> bool {
    let _ = unsafe { *p };
    unsafe { std::mem::transmute::<[u8; 1], bool>([2]) }
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let a: u8 = kani::any();
    let _ = unsafe { g(&raw const a) };
}

fn caller_body() {
    let x: u8 = 0;
    let mut y: u8 = 0;
    let py = &raw mut y;
    let s = unsafe { &*py };
    let r = unsafe { g(&raw const x) };
    if unsafe { (&raw const r as *const u8).add(OFF).cast::<u8>().read_unaligned() } == 2u8 {
        unsafe { *py = 1 };
        let _w = *s;
    }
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
