// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// A reborrow of a `!Unpin` place behind a reference read from memory (`r.p`) holds the tag of
// that stored reference, not `r`'s, so `r`'s tag is still dropped when its storage ends and
// seventy iterations stay within the tag-table fallback's capacity (`KANI_ALIASING_MONITOR=table`);
// the watched-tag monitor has no bound on the number of tags.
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

#[kani::proof]
#[kani::unwind(72)]
fn ok_unpin_reborrow_through_field_loop() {
    let mut outer = Outer { inner: P { v: 0 } };
    let mut h = Holder { p: &mut outer };
    let mut i = 0u8;
    while i < 70 {
        let r = &mut h;
        let d = &mut r.p.inner;
        d.v = i;
        i += 1;
    }
    assert!(h.p.inner.v == 69);
}
