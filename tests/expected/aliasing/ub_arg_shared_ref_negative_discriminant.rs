// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A protected shared reference argument inside a `repr(i32)` enum variant with discriminant -7:
// writing through the parent while the function runs is UB.
#[repr(i32)]
enum E<'a> {
    A(&'a i32) = -7,
    #[allow(dead_code)]
    B = 3,
}

#[inline(never)]
fn f(p: *mut i32, _e: E) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ub_arg_shared_ref_negative_discriminant() {
    let mut x = 0;
    let p = &raw mut x;
    unsafe { f(p, E::A(&*p)) };
}
