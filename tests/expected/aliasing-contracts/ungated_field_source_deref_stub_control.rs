// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of `ungated_field_source_deref_stub`: the same program with a `Deref` that calls no
//! stub (Miri: UB, as there). GATED: the placement is not covered (not separate allocations).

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
