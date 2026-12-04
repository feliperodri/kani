// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A reference nested deeper than the tracked pointers, inside `ManuallyDrop`, which Miri does not
// retag: no protector, and the checks do not fail. (`ManuallyDrop::new` gets the reference at a
// depth the checks track.)
use std::mem::ManuallyDrop;
struct W0<'a>(&'a mut i32);
struct W1<'a>(W0<'a>);
struct W2<'a>(W1<'a>);
struct W3<'a>(W2<'a>);
struct W4<'a>(W3<'a>);
struct W5<'a>(W4<'a>);
struct V1<'a>(ManuallyDrop<W5<'a>>);
struct V2<'a>(V1<'a>);
struct V3<'a>(V2<'a>);
struct V4<'a>(V3<'a>);

#[inline(never)]
fn f(p: *mut i32, _v: V4) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ok_arg_ref_too_deep_manually_drop() {
    let mut x = 0;
    let p = &raw mut x;
    let w = ManuallyDrop::new(W5(W4(W3(W2(W1(W0(unsafe { &mut *p })))))));
    unsafe { f(p, V4(V3(V2(V1(w))))) };
}
