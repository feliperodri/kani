// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The source `w.r` reaches its field through a user `Deref`, which calls the stubbed footprint
//! function `id`. The stub computes the holders of its sources once, in specification mode, before
//! its checks, so `id`'s stub records nothing there and cannot change `f`'s checks. The caller,
//! whose `p` and `w.r` point into one allocation, is GATED: its read through `s` is undefined
//! behavior (Miri: UB, "read access ... is forbidden"), which `f`'s stub misses. For lifting the
//! gate (not done in this version), the placement is not covered: the allocations are not separate.
//! Before, `id`'s stub set the coverage of its own call inside `f`'s checks, which let `f`'s gate
//! pass there: VERIFIED. Both proofs are generated pointer harnesses, which lifting the gate needs.

use std::ops::Deref;

#[kani::footprint()]
fn id(b: bool) -> bool {
    b
}

#[kani::proof_for_contract(id)]
#[kani::pointer_harness(1)]
fn check_id() {
    let _ = id(kani::any());
}

struct H {
    r: *const u8,
}

struct W {
    h: H,
}

impl Deref for W {
    type Target = H;
    fn deref(&self) -> &H {
        let _ = id(true);
        &self.h
    }
}

#[kani::footprint(rd(p), rd(w.r))]
unsafe fn f(p: *mut u8, w: W) {
    if p as *const u8 == w.h.r {
        unsafe { *p = 9 };
    }
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { f(&raw mut a, W { h: H { r: &raw const b } }) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    unsafe { f(px, W { h: H { r: px } }) };
    let _v = *s;
}

#[kani::proof]
#[kani::stub_verified(f)]
#[kani::stub_verified(id)]
fn caller() {
    caller_body()
}
