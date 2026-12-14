// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// As `ub_arg_box_too_deep`, with the `Box` two levels deeper, one level above the bound: the
// bound falls right below the `Box`.
// Miri also retags the value where it is built (a struct or array literal, a typed write
// validated under the default retag mode), and the checks cannot track the pointer there
// either: they fail as unsupported where the value is built, before the call.
struct B0(Box<i32>);
struct B1(B0);
struct B2(B1);
struct B3(B2);
struct B4(B3);
struct B5(B4);
struct B6(B5);

#[inline(never)]
fn f(p: *mut i32, w: B6) {
    unsafe { *p = 1 };
    std::mem::forget(w);
}

#[kani::proof]
fn ub_arg_box_too_deep_seven() {
    let mut b = Box::new(0);
    let p: *mut i32 = &mut *b;
    f(p, B6(B5(B4(B3(B2(B1(B0(b))))))));
}
