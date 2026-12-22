// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options -Z valid-value-checks --cbmc-args --object-bits 12

//! With valid-value checks, a raw pointer argument whose `[bool; 8]` pointee does not fit in the
//! generated harness's window, over the bytes 2, which the body reads as `bool`s: the stub's
//! entry checks that the pointee holds a value of its type, and the stub stays GATED. Miri: the
//! typed read of the invalid `bool` is undefined behavior.

#![allow(unused)]

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn peek(p: *const [bool; 8]) -> u8 {
    let b = unsafe { (*p)[0] };
    b as u8
}

#[cfg(kani)]
#[kani::proof_for_contract(peek)]
#[kani::pointer_harness(4)]
fn check_peek() {
    let a: [bool; 8] = kani::any();
    let _ = unsafe { peek(&raw const a) };
}

fn caller_body() {
    let x: [u8; 8] = [2; 8];
    let _ = unsafe { peek(&raw const x as *const [bool; 8]) };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(peek)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
