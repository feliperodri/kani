// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --harness aliased --cbmc-args --object-bits 12

//! The generated window counts a `&mut T` argument as protected only where its entry retag
//! protects it: `T: Unpin` and `T: UnsafeUnpin`. `W` is `Unpin` by a manual impl but holds a
//! `PhantomPinned`, so its `&mut` is not retagged, and `p` may point into it: a placement the
//! generated proof never made, where the body's reborrow of `r.v` is disabled by the write through
//! `p` (Miri: UB). The placement check fails closed.

use std::marker::PhantomPinned;

struct W {
    v: u8,
    _pin: PhantomPinned,
}

impl Unpin for W {}

#[kani::footprint(wr(r), wr(p), wr(r))]
#[kani::modifies(&r.v, p)]
unsafe fn store_two(r: &mut W, p: *mut u8) {
    let t = &mut r.v;
    unsafe { *p = 2 };
    *t = 1;
}

#[kani::proof_for_contract(store_two)]
#[kani::pointer_harness(2)]
fn check_store_two() {
    let mut w = W { v: kani::any(), _pin: PhantomPinned };
    let mut b: u8 = kani::any();
    unsafe { store_two(&mut w, &raw mut b) };
}

#[kani::proof]
#[kani::stub_verified(store_two)]
fn aliased() {
    let mut w = W { v: 0, _pin: PhantomPinned };
    let pw = &raw mut w;
    let p = unsafe { &raw mut (*pw).v };
    unsafe { store_two(&mut *pw, p) };
}
