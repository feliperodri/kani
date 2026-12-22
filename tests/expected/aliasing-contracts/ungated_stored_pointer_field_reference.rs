// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `ungated_stored_pointer_behind_ref`, with the pointer stored behind a reference that is a
//! field of a by-value argument (`w.h`), which the footprint reads: the placement check counts
//! `w.h.r` as well as `w.h` and `p`. In the caller `w.h.r` and `p` point into `x`, and the
//! body's write disables `s` (undefined behavior). The call stays GATED.

struct H {
    r: *const u8,
}

struct W<'a> {
    h: &'a H,
}

#[kani::footprint(rd(p), rd(w.h))]
unsafe fn f(p: *mut u8, w: W) -> u8 {
    if p as *const u8 == w.h.r {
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
    let _ = unsafe { f(&raw mut a, W { h: &h }) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let h = H { r: px };
    let _ = unsafe { f(px, W { h: &h }) };
    let _v = *s;
}
