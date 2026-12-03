// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// As `ub_unpin_reborrow_outlives_ref`, with the reborrow that carries `r`'s tag kept in a field of
// a local struct.
struct P {
    v: u8,
}
impl !Unpin for P {}
struct Outer {
    inner: P,
}
impl Unpin for Outer {}
struct W<'a>(&'a mut P);

#[kani::proof]
fn ub_unpin_reborrow_in_struct_outlives_ref() {
    let mut outer = Outer { inner: P { v: 0 } };
    let raw = &raw mut outer;
    let s: W<'_>;
    {
        let r: &mut Outer = unsafe { &mut *raw };
        s = W(&mut r.inner);
    }
    unsafe { (*raw).inner.v = 5 };
    let mut y = 0u8;
    let q = &mut y;
    *q = 1;
    s.0.v = 1;
}
