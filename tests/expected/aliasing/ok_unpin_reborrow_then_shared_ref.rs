// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// Safe code: `s`, a `&mut` to a field that is not `Unpin` (not retagged, so it holds `r`'s tag),
// outlives `r`. Were `r`'s tag dropped when its storage ends, the shared reference `q` would reuse
// its number, and the write through `s` would be checked against `q`'s read-only permission.
struct P {
    v: u8,
}
impl !Unpin for P {}
struct Outer {
    inner: P,
}
impl Unpin for Outer {}

#[kani::proof]
fn ok_unpin_reborrow_then_shared_ref() {
    let mut outer = Outer { inner: P { v: 0 } };
    let s: &mut P;
    {
        let r: &mut Outer = &mut outer;
        s = &mut r.inner;
    }
    let y = 7u8;
    let q = &y;
    assert!(*q == 7);
    s.v = 1;
    assert!(outer.inner.v == 1);
}
