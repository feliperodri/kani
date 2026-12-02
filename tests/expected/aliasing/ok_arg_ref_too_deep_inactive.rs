// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A nested reference the checks cannot track, in an enum variant the argument is not in: Miri
// retags nothing, and the checks do not fail.
struct W0<'a>(&'a mut i32);
struct W1<'a>(W0<'a>);
struct W2<'a>(W1<'a>);
struct W3<'a>(W2<'a>);
struct W4<'a>(W3<'a>);
struct W5<'a>(W4<'a>);
struct W6<'a>(W5<'a>);
struct W7<'a>(W6<'a>);
struct W8<'a>(W7<'a>);

#[inline(never)]
fn f(p: *mut i32, _o: Option<W8>) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ok_arg_ref_too_deep_inactive() {
    let mut x = 0;
    let p = &raw mut x;
    unsafe { f(p, None) };
}
