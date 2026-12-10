// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The same nested enums as `ub_arg_ref_nested_negative_discriminants`, with the inner variant that
// holds no reference: Miri retags nothing, and the write through `p` is fine.
#[repr(i16)]
enum In<'a> {
    #[allow(dead_code)]
    A(&'a mut i32) = -300,
    B = 7,
}

#[repr(i32)]
enum Out<'a> {
    X(In<'a>) = -2,
    #[allow(dead_code)]
    Y = 1,
}

#[inline(never)]
fn f(p: *mut i32, _o: Out) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ok_arg_ref_nested_negative_discriminants_inactive() {
    let mut x = 0;
    let p = &raw mut x;
    f(p, Out::X(In::B));
    assert!(x == 1);
}
