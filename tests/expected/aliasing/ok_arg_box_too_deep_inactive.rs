// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The nested `Box` of `ub_arg_box_too_deep`, in an enum variant the argument is not in: Miri
// retags nothing, and the checks do not fail.
struct B0(Box<i32>);
struct B1(B0);
struct B2(B1);
struct B3(B2);
struct B4(B3);

#[inline(never)]
fn f(p: *mut i32, w: Option<B4>) {
    unsafe { *p = 1 };
    std::mem::forget(w);
}

#[kani::proof]
fn ok_arg_box_too_deep_inactive() {
    let mut b = Box::new(0);
    let p: *mut i32 = &mut *b;
    f(p, None);
    assert!(*b == 1);
}
