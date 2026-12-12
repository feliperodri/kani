// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A `&mut` nested too deeply for the checks to track, inside an enum variant with a negative
// discriminant: the checks must fail in the active variant.
// Miri also retags the value where it is built (a struct or array literal, a typed write
// validated under the default retag mode), and the checks cannot track the pointer there
// either: they fail as unsupported where the value is built, before the call.
struct W0<'a>(&'a mut i32);
struct W1<'a>(W0<'a>);
struct W2<'a>(W1<'a>);
struct W3<'a>(W2<'a>);
struct W4<'a>(W3<'a>);
struct W5<'a>(W4<'a>);
struct W6<'a>(W5<'a>);
struct W7<'a>(W6<'a>);
struct W8<'a>(W7<'a>);

#[repr(i8)]
enum E<'a> {
    A(W8<'a>) = -1,
    #[allow(dead_code)]
    B = 0,
}

#[inline(never)]
fn f(p: *mut i32, _e: E) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ub_arg_ref_too_deep_negative_discriminant() {
    let mut x = 0;
    let p = &raw mut x;
    unsafe { f(p, E::A(W8(W7(W6(W5(W4(W3(W2(W1(W0(&mut *p))))))))))) };
}
