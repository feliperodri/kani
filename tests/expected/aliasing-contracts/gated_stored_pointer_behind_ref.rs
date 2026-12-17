// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A pointer stored behind a reference argument: the body writes through `p` only where
//! `p == h.r`, which no execution of the generated proof reaches (`h.r` points to the harness's
//! `b`), so the footprint `rd(p)` is proved. In the caller, `h.r` and `p` point into `x`, and
//! the body's write disables `s` (undefined behavior at the read of `s`, as Miri reports), which
//! the stub misses: the call stays GATED. The placement check for lifting the gate (not done in
//! this version) counts the pointers stored in the arguments' pointees too: two pointers into `x`.

struct H {
    r: *const u8,
}

#[kani::footprint(rd(p))]
unsafe fn f(p: *mut u8, h: &H) -> u8 {
    if p as *const u8 == h.r {
        unsafe { *p = 9 };
    }
    unsafe { *p }
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let h = H { r: &raw const b };
    let _ = unsafe { f(&raw mut a, &h) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let h = H { r: px };
    let _ = unsafe { f(px, &h) };
    let _v = *s;
}
