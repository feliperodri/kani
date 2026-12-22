// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer argument under a union type: the call passes `p` and a `MaybeUninit<usize>` that
//! holds `p` (a `transmute` keeps its provenance). A union with bytes may hold any pointer, so the
//! placement check cannot count the argument's pointers: the placement is unknown (GATED). Miri: the
//! write through the converted pointer disables `s`, and reading `s` is undefined behavior.

use std::mem::MaybeUninit;

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn f(p: *mut u8, h: MaybeUninit<usize>) -> u8 {
    let q = unsafe { std::mem::transmute::<MaybeUninit<usize>, *mut u8>(h) };
    if q == p {
        unsafe { *q = 9 };
    }
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw mut a, MaybeUninit::new(0)) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let h = unsafe { std::mem::transmute::<*mut u8, MaybeUninit<usize>>(px) };
    let _ = unsafe { f(px, h) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
