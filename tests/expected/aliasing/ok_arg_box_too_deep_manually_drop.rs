// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A `Box` nested as deep as in `ub_arg_box_too_deep`, but inside `ManuallyDrop`, which Miri does
// not retag: no protector, and the checks do not fail. (`ManuallyDrop::new` gets the `Box` at a
// depth the checks track, so its own entry retag is checked.)
use std::mem::ManuallyDrop;
struct B0(Box<i32>);
struct V1(ManuallyDrop<B0>);
struct V2(V1);
struct V3(V2);
struct V4(V3);
struct V5(V4);

#[inline(never)]
fn f(p: *mut i32, _w: V5) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ok_arg_box_too_deep_manually_drop() {
    let mut b = Box::new(0);
    let p: *mut i32 = &mut *b;
    let m = ManuallyDrop::new(B0(b));
    f(p, V5(V4(V3(V2(V1(m))))));
}
