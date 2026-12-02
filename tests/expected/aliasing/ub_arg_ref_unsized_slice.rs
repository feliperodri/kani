// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Writing through an alias of a `&mut` inside a slice passed by value (`unsized_fn_params`). Miri
// retags and protects every element at function entry; the checks cannot enumerate the elements
// of a slice of unknown length, so they must fail as unsupported rather than pass.
#![allow(incomplete_features)]
#![feature(unsized_fn_params)]

#[inline(never)]
fn f(p: *mut i32, _s: [&mut i32]) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ub_arg_ref_unsized_slice() {
    let mut x = 0;
    let p = &raw mut x;
    let b: Box<[&mut i32]> = Box::new([unsafe { &mut *p }]);
    f(p, *b);
}
