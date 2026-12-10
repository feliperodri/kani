// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A slice of raw pointers passed by value: Miri retags nothing in it, so the write while the
// function runs is fine, and the checks do not fail on the slice they cannot enumerate.
#![allow(incomplete_features)]
#![feature(unsized_fn_params)]

#[inline(never)]
fn f(p: *mut i32, _s: [*mut i32]) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ok_arg_raw_unsized_slice() {
    let mut x = 0;
    let p = &raw mut x;
    let b: Box<[*mut i32]> = Box::new([p]);
    f(p, *b);
}
