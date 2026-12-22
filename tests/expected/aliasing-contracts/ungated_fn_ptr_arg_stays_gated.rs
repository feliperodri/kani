// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer argument under a function-pointer type: the call passes `p` and a `fn()` that holds `p`
//! (a `transmute` keeps its provenance). The placement check reads the argument's function pointer
//! word, which points into the tracked object, so the placement is unknown (GATED). Miri: the write
//! through the converted pointer disables `s`, and reading `s` is undefined behavior.

fn d1() {}

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn f(p: *mut u8, h: fn()) -> u8 {
    let q = unsafe { std::mem::transmute::<fn(), *mut u8>(h) };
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
    let _ = unsafe { f(&raw mut a, d1) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let h: fn() = unsafe { std::mem::transmute::<*mut u8, fn()>(px) };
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
