// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The source `w.r` of keep 1 reaches its field through a user `Deref`, which calls the stubbed
//! footprint function `g`, whose keep is a `same(q)` of the caller's `px`. The holders of the
//! stub's sources are computed once, in specification mode, before its checks, so `g`'s stub cannot
//! run between `f`'s keeps: `f`'s `same(ret.0)` keep gets keep 0's tag, the shared reborrow, and
//! the caller's write through it is undefined behavior (Miri: UB, "write access ... is forbidden"),
//! which both harnesses report. Before, `g`'s keep wrote its tag where `f`'s `same(ret.0)` read
//! keep 0's, and `caller` was GATED.

use std::ops::Deref;

#[kani::footprint(returns(ret = same(q)))]
#[kani::ensures(|r: &*mut u8| *r == q)]
unsafe fn g(q: *mut u8) -> *mut u8 {
    q
}

#[kani::proof_for_contract(g)]
fn check_g() {
    let mut z: u8 = kani::any();
    let _ = unsafe { g(&raw mut z) };
}

struct H {
    r: *const u8,
}

struct W {
    h: H,
    root: *mut u8,
}

impl Deref for W {
    type Target = H;
    fn deref(&self) -> &H {
        let _ = unsafe { g(self.root) };
        &self.h
    }
}

#[kani::footprint(rd(p), rd(w.r), returns(ret.0 = keep_shr(p)), returns(ret.1 = keep_shr(w.r)), returns(ret.2 = same(ret.0)))]
#[kani::ensures(|r: &(*const u8, *const u8, *mut u8)| r.0 == p as *const u8 && r.2 == p)]
unsafe fn f(p: *mut u8, w: W) -> (*const u8, *const u8, *mut u8) {
    let s: &u8 = unsafe { &*p };
    let a = s as *const u8;
    let t: &u8 = unsafe { &*w.h.r };
    (a, t as *const u8, a as *mut u8)
}

#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let mut z: u8 = kani::any();
    let _ = unsafe { f(&raw mut a, W { h: H { r: &raw const b }, root: &raw mut z }) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let mut y = 0u8;
    let (_a, _b, c) = unsafe { f(px, W { h: H { r: &raw const y }, root: px }) };
    unsafe { *c = 5 };
    y += 1;
    let _ = y;
}

#[kani::proof]
#[kani::stub_verified(f)]
#[kani::stub_verified(g)]
fn caller() {
    caller_body()
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller_control() {
    caller_body()
}
