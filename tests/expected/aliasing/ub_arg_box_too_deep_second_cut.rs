// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// As `ub_arg_box_too_deep`, nested deeper still: the bound cuts the argument at `B4`, and the walk
// of the cut part, which has bounds of its own, falls inside the `Box` again.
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
struct B7(B6);
struct B8(B7);
struct B9(B8);
struct B10(B9);
struct B11(B10);
struct B12(B11);

#[inline(never)]
fn f(p: *mut i32, w: B12) {
    unsafe { *p = 1 };
    std::mem::forget(w);
}

#[kani::proof]
fn ub_arg_box_too_deep_second_cut() {
    let mut b = Box::new(0);
    let p: *mut i32 = &mut *b;
    f(p, B12(B11(B10(B9(B8(B7(B6(B5(B4(B3(B2(B1(B0(b))))))))))))));
}
