// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Writing through an alias of a protected `&mut` argument nested deeper than the pointers whose
// tags the checks track in one value. Miri retags and protects it at function entry; the checks
// cannot, so they must fail as unsupported rather than pass.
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

#[inline(never)]
fn f(p: *mut i32, _w: W8) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ub_arg_ref_too_deep() {
    let mut x = 0;
    let p = &raw mut x;
    unsafe { f(p, W8(W7(W6(W5(W4(W3(W2(W1(W0(&mut *p)))))))))) };
}
