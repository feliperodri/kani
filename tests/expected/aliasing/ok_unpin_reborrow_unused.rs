// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// Control for `ub_unpin_reborrow_outlives_ref`: the reborrow `s` that keeps `r`'s tag alive is
// never used after the raw pointer's write disables that tag, so there is nothing to report.
struct P {
    v: u8,
}
impl !Unpin for P {}
struct Outer {
    inner: P,
}
impl Unpin for Outer {}

#[kani::proof]
fn ok_unpin_reborrow_unused() {
    let mut outer = Outer { inner: P { v: 0 } };
    let raw = &raw mut outer;
    let s: &mut P;
    {
        let r: &mut Outer = unsafe { &mut *raw };
        s = &mut r.inner;
        s.v = 1;
    }
    unsafe { (*raw).inner.v += 1 };
    let mut y = 0u8;
    let q = &mut y;
    *q = 1;
    assert!(unsafe { (*raw).inner.v } == 2);
    assert!(y == 1);
}
