// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The source `w.r` reaches its field through a user `Deref`, which calls the stubbed footprint
//! function `id`, and the holders of the stub's sources are computed once, in specification mode,
//! before its checks. The caller, which passes `q` and `w.r` into one byte, fails closed at the
//! placement check (Miri: UB, "write access ... is forbidden"). Before, `id`'s stub reset the
//! placement check between `f`'s items, and the caller was only GATED. The control, whose `Deref`
//! calls no stub, is `fail_field_source_deref_stub_control`.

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
    r: *mut u8,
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

#[kani::footprint(wr(q), wr(w.r))]
#[kani::modifies(q, w.h.r)]
unsafe fn f(q: *mut u8, w: W) {
    let r: &mut u8 = unsafe { &mut *w.h.r };
    unsafe { *q = 1 };
    *r = 2;
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { f(&raw mut a, W { h: H { r: &raw mut b } }) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    unsafe { f(px, W { h: H { r: px } }) };
}

#[kani::proof]
#[kani::stub_verified(f)]
#[kani::stub_verified(id)]
fn caller() {
    caller_body()
}
