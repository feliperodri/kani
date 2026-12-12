// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Writing through an alias of a protected `&mut` argument in an array element past the elements
// whose tags the checks track. rustc first copies `a` into a temporary for the call, and Miri
// retags every element of that copy: the checks cannot retag the element past the bound, so they
// fail there, before function entry (`ub_arg_ref_array_past_bound_in_call` reaches it).
#[inline(never)]
fn f(p: *mut i32, _a: [Option<&mut i32>; 20]) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ub_arg_ref_array_past_bound() {
    let mut x = 0;
    let p = &raw mut x;
    let mut a: [Option<&mut i32>; 20] = Default::default();
    a[19] = Some(unsafe { &mut *p });
    unsafe { f(p, a) };
}
