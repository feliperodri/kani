// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// Safe code (no undefined behavior under either model) that the checks cannot decide. Each
// iteration's `s` is a reborrow of a `!Unpin` field that holds `r`'s tag, so that tag is kept
// when `r`'s storage ends. Seventy iterations need more tags than the checks have: the access
// through the reference created past the capacity cannot be checked and fails as unsupported.
// It must never pass, and it must not reuse a kept tag.
struct P {
    v: u8,
}
impl !Unpin for P {}
struct Outer {
    inner: P,
}
impl Unpin for Outer {}

#[kani::proof]
#[kani::unwind(72)]
fn unsupported_unpin_reborrow_loop_capacity() {
    let mut outer = Outer { inner: P { v: 0 } };
    let mut i = 0u8;
    while i < 70 {
        let r = &mut outer;
        let s = &mut r.inner;
        s.v = i;
        i += 1;
    }
    assert!(outer.inner.v == 69);
}
