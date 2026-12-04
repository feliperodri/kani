// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Writing through an alias of a protected `&mut` argument that comes after more pointer arguments
// than calls pass tags for. Its tag is unknown, so the checks cannot protect it.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn f(p: *mut i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _r: &mut i32) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ub_arg_ref_past_tag_slots() {
    let mut x = 0;
    let y = 0;
    let p = &raw mut x;
    unsafe { f(p, &y, &y, &y, &y, &y, &y, &y, &mut *p) };
}
