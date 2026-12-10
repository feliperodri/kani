// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// An enum with a negative discriminant whose variant holds no reference: Miri retags nothing, and
// the write through `p` is fine.
#[repr(i8)]
enum E<'a> {
    #[allow(dead_code)]
    A(&'a mut i32) = -1,
    B = 0,
}

#[inline(never)]
fn f(p: *mut i32, _e: E) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ok_arg_ref_negative_discriminant_inactive() {
    let mut x = 0;
    let p = &raw mut x;
    f(p, E::B);
    assert!(x == 1);
}
