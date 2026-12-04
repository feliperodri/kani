// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A protected `&mut` inside an enum variant with a negative discriminant, after more pointer
// arguments than calls pass tags for: the checks cannot track its tag and must fail in the active
// variant.
#[repr(i8)]
enum E<'a> {
    A(&'a mut i32) = -1,
    #[allow(dead_code)]
    B = 0,
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn f(p: *mut i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _e: E) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ub_arg_ref_past_tag_slots_negative_discriminant() {
    let mut x = 0;
    let y = 0;
    let p = &raw mut x;
    unsafe { f(p, &y, &y, &y, &y, &y, &y, &y, E::A(&mut *p)) };
}
