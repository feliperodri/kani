// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// As `ub_unpin_reborrow_outlives_ref`, but the reference created after `r`'s storage ends is
// never used: creating it is enough to reuse a dropped tag number.
struct P {
    v: u8,
}
impl !Unpin for P {}
struct Outer {
    inner: P,
}
impl Unpin for Outer {}

#[kani::proof]
fn ub_unpin_reborrow_outlives_ref_unused() {
    let mut outer = Outer { inner: P { v: 0 } };
    let raw = &raw mut outer;
    let s: &mut P;
    {
        let r: &mut Outer = unsafe { &mut *raw };
        s = &mut r.inner;
    }
    unsafe { (*raw).inner.v = 5 };
    let mut y = 0u8;
    let _q = &mut y;
    s.v = 1;
}
