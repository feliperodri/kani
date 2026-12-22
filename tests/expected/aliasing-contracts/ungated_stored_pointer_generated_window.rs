// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer stored behind a reference argument, with two raw pointer arguments in one array within
//! the generated proof's window, which only that proof covers: the body writes through `p` only
//! where `q == h.r`, which no execution of the proof reaches (`h.r` points to the harness's `b`).
//! In the caller `h.r` is `q`, and the body's write disables `s` (undefined behavior). `h.r` is a
//! pointer into the array that the generated harness does not generate, so the call stays GATED.

struct H {
    r: *const u8,
}

#[kani::footprint(rd(p), rd(q))]
unsafe fn f(p: *mut u8, q: *const u8, h: &H) -> u8 {
    if q == h.r {
        unsafe { *p = 9 };
    }
    unsafe { *p ^ *q }
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(2)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let c: u8 = kani::any();
    let h = H { r: &raw const b };
    let _ = unsafe { f(&raw mut a, &raw const c, &h) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut x = [0u8; 2];
    let px = &raw mut x as *mut u8;
    let s: &u8 = unsafe { &*px };
    let q = unsafe { px.add(1) } as *const u8;
    let h = H { r: q };
    let _ = unsafe { f(px, q, &h) };
    let _v = *s;
}
