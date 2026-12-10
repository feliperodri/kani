// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// As `ub_unpin_reborrow_outlives_ref`, with the reborrow made by a `ref mut` binding of a match
// on `r` (default binding mode): the binding is `&mut (*r).inner`, which is not retagged and
// holds `r`'s tag. Found by the S7 review (REVIEW-SOUND-S7-tb1/a3, a4_match).
struct P {
    v: u8,
}
impl !Unpin for P {}
struct Outer {
    inner: P,
}
impl Unpin for Outer {}

#[inline(never)]
fn id(x: u8) -> u8 {
    let r = &x;
    *r
}

#[kani::proof]
fn ub_unpin_reborrow_match_binding() {
    let mut outer = Outer { inner: P { v: 0 } };
    let raw = &raw mut outer;
    let s: &mut P;
    {
        let r: &mut Outer = unsafe { &mut *raw };
        s = match r {
            Outer { inner } => inner,
        };
    }
    let _ = id(0);
    unsafe { (*raw).inner.v = 5 };
    let mut y = 0u8;
    let q = &mut y;
    *q = 1;
    s.v = 1;
}
