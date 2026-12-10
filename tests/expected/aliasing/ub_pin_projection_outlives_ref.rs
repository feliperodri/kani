// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// A pin projection (`Pin::new_unchecked(&mut r.inner)` of a field that is not `Unpin`) gives
// the pinned reference `r`'s tag. It stays alive when `r`'s storage ends. The call to `id`
// replaces the record of the tags `Pin::new_unchecked` returned, which kept it by accident.
use std::pin::Pin;

struct P {
    v: u8,
}
impl !Unpin for P {}
struct Outer {
    inner: P,
}
impl Unpin for Outer {}

/// Creates a tag, so its return replaces the record of the tags the last call returned.
#[inline(never)]
fn id(x: u8) -> u8 {
    let r = &x;
    *r
}

#[kani::proof]
fn ub_pin_projection_outlives_ref() {
    let mut outer = Outer { inner: P { v: 0 } };
    let raw = &raw mut outer;
    let s: Pin<&mut P>;
    {
        let r: &mut Outer = unsafe { &mut *raw };
        s = unsafe { Pin::new_unchecked(&mut r.inner) };
        id(0);
    }
    unsafe { (*raw).inner.v = 5 };
    let mut y = 0u8;
    let q = &mut y;
    *q = 1;
    unsafe { s.get_unchecked_mut().v = 1 };
}
