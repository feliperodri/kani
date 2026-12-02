// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Writing through an alias of a protected `&mut` argument in an array element past the elements
// whose tags the checks track.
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
