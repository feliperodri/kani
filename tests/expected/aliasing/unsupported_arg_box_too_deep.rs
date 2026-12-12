// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The control of `ub_arg_box_too_deep`: the write happens after the call. Miri accepts it, but the
// checks still cannot protect the nested `Box`, so they are inconclusive.
// Miri also retags the value where it is built (a struct or array literal, a typed write
// validated under the default retag mode), and the checks cannot track the pointer there
// either: they fail as unsupported where the value is built, before the call.
struct B0(Box<i32>);
struct B1(B0);
struct B2(B1);
struct B3(B2);
struct B4(B3);

#[inline(never)]
fn f(_p: *mut i32, w: B4) {
    std::mem::forget(w);
}

#[kani::proof]
fn unsupported_arg_box_too_deep() {
    let mut b = Box::new(0);
    let p: *mut i32 = &mut *b;
    f(p, B4(B3(B2(B1(B0(b))))));
    unsafe { *p = 1 };
}
