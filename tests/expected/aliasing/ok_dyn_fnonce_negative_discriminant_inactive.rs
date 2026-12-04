// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for `ub_dyn_fnonce_negative_discriminant_past_tag_slots`: the same call through the
//! vtable shim of `Box<dyn FnOnce>` with the enum in its variant without a reference. Miri
//! retags nothing in it and the write is fine, so the unsupported check for the reference past
//! the tag slots must not fire in this variant.

#[repr(i8)]
enum E<'a> {
    #[allow(dead_code)]
    A(&'a mut i32) = -1,
    B = 0,
}

type F<'a> = dyn FnOnce(*mut i32, &i32, &i32, &i32, &i32, &i32, &i32, E<'a>) + 'a;

#[kani::proof]
fn ok_dyn_fnonce_negative_discriminant_inactive() {
    let mut x = 0i32;
    let y = 0i32;
    let p = &raw mut x;
    let b: Box<F<'_>> = Box::new(
        |p: *mut i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _e: E<'_>| unsafe {
            *p = 1
        },
    );
    b(p, &y, &y, &y, &y, &y, &y, E::B);
    assert!(x == 1);
}
