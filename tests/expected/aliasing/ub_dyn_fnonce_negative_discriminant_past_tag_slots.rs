// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! As `ub_dyn_fnonce_negative_discriminant_last_tag_slot`, with one more argument before the
//! enum, so that its `&mut` comes after the eight argument tag slots. Miri reports UB (the write
//! through the alias while the reference is protected). The checks cannot track the reference's
//! tag, so they must fail as unsupported in the active variant, never succeed.

#[repr(i8)]
enum E<'a> {
    A(&'a mut i32) = -1,
    #[allow(dead_code)]
    B = 0,
}

type F<'a> = dyn FnOnce(*mut i32, &i32, &i32, &i32, &i32, &i32, &i32, E<'a>) + 'a;

#[kani::proof]
fn ub_dyn_fnonce_negative_discriminant_past_tag_slots() {
    let mut x = 0i32;
    let y = 0i32;
    let p = &raw mut x;
    let b: Box<F<'_>> = Box::new(
        |p: *mut i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _e: E<'_>| unsafe {
            *p = 1
        },
    );
    b(p, &y, &y, &y, &y, &y, &y, E::A(unsafe { &mut *p }));
}
