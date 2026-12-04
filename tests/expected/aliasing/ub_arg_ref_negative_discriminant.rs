// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Writing through an alias of a protected `&mut` argument inside an enum variant whose discriminant
// is negative. Miri retags and protects the reference of the active variant; the checks must find
// the variant active although the discriminant's type is signed.
#[repr(i8)]
enum E<'a> {
    A(&'a mut i32) = -1,
    #[allow(dead_code)]
    B = 0,
}

#[inline(never)]
fn f(p: *mut i32, _e: E) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ub_arg_ref_negative_discriminant() {
    let mut x = 0;
    let p = &raw mut x;
    unsafe { f(p, E::A(&mut *p)) };
}
