// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// A `&mut` to a type that is not `Unpin` is not retagged (Miri does not retag it), so `s` holds
// `r`'s tag. That tag must stay alive when `r`'s storage ends: if the next reference reused its
// number, the write through `s` would act through `q`'s fresh tag instead of the disabled one.
// `Outer` is `Unpin`, so `r` gets a tag of its own.
struct P {
    v: u8,
}
impl !Unpin for P {}
struct Outer {
    inner: P,
}
impl Unpin for Outer {}

#[kani::proof]
fn ub_unpin_reborrow_outlives_ref() {
    let mut outer = Outer { inner: P { v: 0 } };
    let raw = &raw mut outer;
    let s: &mut P;
    {
        let r: &mut Outer = unsafe { &mut *raw };
        s = &mut r.inner;
    }
    // A foreign write: disables `r`'s tag, which `s` carries.
    unsafe { (*raw).inner.v = 5 };
    let mut y = 0u8;
    let q = &mut y;
    *q = 1;
    s.v = 1;
}
