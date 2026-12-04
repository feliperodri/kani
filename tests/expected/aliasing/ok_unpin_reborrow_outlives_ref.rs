// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// A `&mut` to a type that is not `Unpin` carries the tag of the reference it goes through
// (`r`), and stays usable after `r`'s storage ends, interleaved with a newer reference. The raw
// pointer's accesses come after the last use of `s`.
struct P {
    v: u8,
}
impl !Unpin for P {}
struct Outer {
    inner: P,
}
impl Unpin for Outer {}

#[kani::proof]
fn ok_unpin_reborrow_outlives_ref() {
    let mut outer = Outer { inner: P { v: 0 } };
    let raw = &raw mut outer;
    let s: &mut P;
    {
        let r: &mut Outer = unsafe { &mut *raw };
        s = &mut r.inner;
    }
    let mut y = 0u8;
    let q = &mut y;
    *q = 1;
    s.v = 1;
    *q = 2;
    s.v += 1;
    unsafe { (*raw).inner.v += 1 };
    assert!(unsafe { (*raw).inner.v } == 3);
    assert!(y == 2);
}
