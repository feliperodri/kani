// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The control of `ub_arg_ref_past_tag_slots`: the function only writes through the reference.
// Its tag is unknown (not any tag, which reported false aliasing errors), so the checks are
// inconclusive.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn f(_p: *mut i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, _: &i32, r: &mut i32) {
    *r = 2;
}

#[kani::proof]
fn ok_arg_ref_past_tag_slots() {
    let mut x = 0;
    let y = 0;
    let p = &raw mut x;
    unsafe { f(p, &y, &y, &y, &y, &y, &y, &y, &mut *p) };
    unsafe { *p = 1 };
}
