// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The control of `ub_arg_ref_unsized_slice`: the write happens after the call. Miri accepts it,
// but the checks still cannot protect the references in the slice, so they are inconclusive.
#![allow(incomplete_features)]
#![feature(unsized_fn_params)]

#[inline(never)]
fn f(_p: *mut i32, _s: [&mut i32]) {}

#[kani::proof]
fn ok_arg_ref_unsized_slice() {
    let mut x = 0;
    let p = &raw mut x;
    let b: Box<[&mut i32]> = Box::new([unsafe { &mut *p }]);
    f(p, *b);
    unsafe { *p = 1 };
}
