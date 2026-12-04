// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A protected `&mut` inside an enum variant with a negative discriminant, passed through the
//! vtable shim of `Box<dyn FnOnce>` in the last of the eight argument tag slots (the shim's
//! receiver takes the first). The closure writes through an alias while the reference is
//! protected: Miri reports UB. The checks must find the variant active although the
//! discriminant's type is signed, and use the reference's own tag.

#[repr(i8)]
enum E<'a> {
    A(&'a mut i32) = -1,
    #[allow(dead_code)]
    B = 0,
}

type F<'a> = dyn FnOnce(*mut i32, &i32, &i32, &i32, &i32, &i32, E<'a>) + 'a;

#[kani::proof]
fn ub_dyn_fnonce_negative_discriminant_last_tag_slot() {
    let mut x = 0i32;
    let y = 0i32;
    let p = &raw mut x;
    let b: Box<F<'_>> =
        Box::new(|p: *mut i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _e: E<'_>| unsafe {
            *p = 1
        });
    b(p, &y, &y, &y, &y, &y, E::A(unsafe { &mut *p }));
}
