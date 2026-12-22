// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A raw pointer argument whose `[bool; 8]` pointee does not fit in the generated harness's
//! window of 4 bytes, over the bytes 2: the proof covers that pointee with the harness's own
//! values only, so the stub's entry checks that it holds a value of its type, and the stub stays
//! GATED. Miri: the read through the disabled reference is undefined behavior.

#![allow(unused, invalid_value, static_mut_refs)]
use std::mem::{offset_of, size_of};
use std::num::{NonZeroU8, NonZeroU32};

const OFF: usize = 0;

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn g(p: *const [bool; 8]) -> u8 {
    if unsafe { (p as *const u8).add(OFF).cast::<u8>().read_unaligned() } == 2u8 {
        unsafe { *(p as *mut u8) = 0 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(4)]
fn check_g() {
    let a: [bool; 8] = kani::any();
    let _ = unsafe { g(&raw const a) };
}

fn caller_body() {
    let mut x: [u8; 8] = [0; 8];
    unsafe { (x.as_mut_ptr()).add(OFF).cast::<u8>().write_unaligned(2u8) };
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _ = unsafe { g(px as *const [bool; 8]) };
    let _w = s[0];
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
