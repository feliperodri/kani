// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// Each iteration's `r` dies with its storage, while the reborrow of the last iteration, which
// is not retagged and holds that `r`'s tag, is kept after the loop. The write through it after
// a foreign write must fail. From the S7 review (REVIEW-SOUND-S7-tb1/a3, a2_loop_ub, here with
// three iterations).
struct P {
    v: u8,
}
impl !Unpin for P {}
struct Outer {
    inner: P,
}
impl Unpin for Outer {}

#[kani::proof]
#[kani::unwind(5)]
fn ub_unpin_reborrow_kept_across_loop() {
    let mut outer = Outer { inner: P { v: 0 } };
    let raw = &raw mut outer;
    let mut keep: Option<&mut P> = None;
    let mut i = 0u8;
    while i < 3 {
        let r = unsafe { &mut *raw };
        let s = &mut r.inner;
        s.v = i;
        if i == 2 {
            keep = Some(s);
        }
        i += 1;
    }
    unsafe { (*raw).inner.v = 5 };
    let mut y = 0u8;
    let q = &mut y;
    *q = 1;
    keep.unwrap().v = 1;
}
