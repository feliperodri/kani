// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A protected `&mut` argument in a `repr(i16)` variant (-300) inside a `repr(i32)` variant (-2):
// both enums' discriminants are negative, and the reference is retagged only if both match.
#[repr(i16)]
enum In<'a> {
    A(&'a mut i32) = -300,
    #[allow(dead_code)]
    B = 7,
}

#[repr(i32)]
enum Out<'a> {
    X(In<'a>) = -2,
    #[allow(dead_code)]
    Y = 1,
}

#[inline(never)]
fn f(p: *mut i32, _o: Out) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ub_arg_ref_nested_negative_discriminants() {
    let mut x = 0;
    let p = &raw mut x;
    unsafe { f(p, Out::X(In::A(&mut *p))) };
}
