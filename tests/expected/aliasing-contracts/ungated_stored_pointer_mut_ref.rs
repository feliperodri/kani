// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `ungated_stored_pointer_behind_ref`, with the pointer stored behind a `&mut` argument that
//! the body also writes (the footprint names it): `h.r` aliases `p` only in the caller, where
//! the body's write through `p` disables `s` (undefined behavior). The call stays GATED.

struct H {
    r: *const u8,
    n: u8,
}

#[kani::footprint(rd(p), wr(h))]
#[kani::modifies(&mut h.n)]
unsafe fn f(p: *mut u8, h: &mut H) -> u8 {
    h.n = 1;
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
    let mut h = H { r: &raw const b, n: kani::any() };
    let _ = unsafe { f(&raw mut a, &mut h) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let mut h = H { r: px, n: 0 };
    let _ = unsafe { f(px, &mut h) };
    let _v = *s;
}
