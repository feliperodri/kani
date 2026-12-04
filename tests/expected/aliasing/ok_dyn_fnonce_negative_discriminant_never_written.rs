// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for `ub_dyn_fnonce_negative_discriminant_last_tag_slot`: the `&mut` of the active
//! variant is created, passed through the vtable shim in the last argument tag slot and
//! protected, but nothing writes through an alias while it is protected. Miri reports no UB.

#[repr(i8)]
enum E<'a> {
    A(&'a mut i32) = -1,
    #[allow(dead_code)]
    B = 0,
}

type F<'a> = dyn FnOnce(*mut i32, &i32, &i32, &i32, &i32, &i32, E<'a>) + 'a;

#[kani::proof]
fn ok_dyn_fnonce_negative_discriminant_never_written() {
    let mut x = 0i32;
    let y = 0i32;
    let p = &raw mut x;
    let b: Box<F<'_>> =
        Box::new(|_p: *mut i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _e: E<'_>| {});
    b(p, &y, &y, &y, &y, &y, E::A(unsafe { &mut *p }));
    unsafe { *p = 1 };
    assert!(x == 1);
}
