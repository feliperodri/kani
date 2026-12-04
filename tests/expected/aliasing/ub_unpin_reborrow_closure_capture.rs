// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
// edition:2021

#![feature(negative_impls)]

// A closure that uses `r.inner` captures it by unique borrow (edition 2021 captures disjoint
// places): the capture is `&mut (*r).inner`, which is not retagged and holds `r`'s tag after
// `r`'s storage ends. From the S7 review (REVIEW-SOUND-S7-tb1/a3, a3_closure).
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
fn ub_unpin_reborrow_closure_capture() {
    let mut outer = Outer { inner: P { v: 0 } };
    let raw = &raw mut outer;
    let mut c;
    {
        let r: &mut Outer = unsafe { &mut *raw };
        c = || {
            let p: &mut P = &mut r.inner;
            p.v = 1;
        };
    }
    let _ = id(0);
    unsafe { (*raw).inner.v = 5 };
    let mut y = 0u8;
    let q = &mut y;
    *q = 1;
    c();
}
