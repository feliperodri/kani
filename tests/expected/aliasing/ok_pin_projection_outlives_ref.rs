// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// A pin projection outlives the reference it was projected from, interleaved with a newer
// reference. The raw pointer's accesses come after the last use of the pinned reference.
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
fn ok_pin_projection_outlives_ref() {
    let mut outer = Outer { inner: P { v: 0 } };
    let raw = &raw mut outer;
    let mut s: Pin<&mut P>;
    {
        let r: &mut Outer = unsafe { &mut *raw };
        s = unsafe { Pin::new_unchecked(&mut r.inner) };
        id(0);
    }
    let mut y = 0u8;
    let q = &mut y;
    *q = 1;
    unsafe { s.as_mut().get_unchecked_mut().v = 1 };
    *q = 2;
    unsafe { s.get_unchecked_mut().v += 1 };
    unsafe { (*raw).inner.v += 1 };
    assert!(unsafe { (*raw).inner.v } == 3);
    assert!(y == 2);
}
