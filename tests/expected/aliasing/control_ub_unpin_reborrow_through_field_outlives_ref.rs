// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// A control: the checks before the fix for reborrows that create no tag already report this
// program at the same line, and it must stay that way. A reborrow of a `!Unpin` place behind a
// reference read from memory (`r.p`) holds that stored reference's tag, not `r`'s. That tag
// stays alive when `r`'s storage ends (and `r`'s own tag is dropped), so the write through `s`
// after a foreign write is still caught.
struct P {
    v: u8,
}
impl !Unpin for P {}
struct Outer {
    inner: P,
}
impl Unpin for Outer {}
struct Holder<'a> {
    p: &'a mut Outer,
}

#[inline(never)]
fn id(x: u8) -> u8 {
    let r = &x;
    *r
}

#[kani::proof]
fn control_ub_unpin_reborrow_through_field_outlives_ref() {
    let mut outer = Outer { inner: P { v: 0 } };
    let raw = &raw mut outer;
    let mut h = Holder { p: unsafe { &mut *raw } };
    let s: &mut P;
    {
        let r: &mut Holder = &mut h;
        s = &mut r.p.inner;
    }
    let _ = id(0);
    unsafe { (*raw).inner.v = 5 };
    let mut y = 0u8;
    let q = &mut y;
    *q = 1;
    s.v = 1;
}
