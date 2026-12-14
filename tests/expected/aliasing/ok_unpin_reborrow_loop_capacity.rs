// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// Safe code (no undefined behavior under either model). Each iteration's `s` is a reborrow of a
// `!Unpin` field that holds `r`'s tag, so that tag is kept when `r`'s storage ends, and seventy
// iterations create a hundred and forty references; the checks verify the harness. With the
// tag-table fallback (`KANI_ALIASING_MONITOR=table`), seventy iterations need more than its 64
// tags: the access through the reference created past its capacity cannot be checked and fails
// as unsupported. It must never pass there, and it must not reuse a kept tag.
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
fn ok_unpin_reborrow_loop_capacity() {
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
