// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The control of `ub_arg_ref_array_past_bound`: every element is `None`, so Miri retags nothing
// and the checks, which test the variant of each element past the bound, do not fail.
#[inline(never)]
fn f(p: *mut i32, _a: [Option<&mut i32>; 20]) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ok_arg_ref_array_past_bound_inactive() {
    let mut x = 0;
    let p = &raw mut x;
    let a: [Option<&mut i32>; 20] = Default::default();
    unsafe { f(p, a) };
}
