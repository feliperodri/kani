// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A `repr(u128)` enum with a discriminant above `u64::MAX`: the variant that holds the reference
// must not be taken for the one that is active (whose discriminant agrees in the low 64 bits).
// Miri retags nothing, and the write through `p` is fine.
#[repr(u128)]
enum E<'a> {
    #[allow(dead_code)]
    A(&'a mut i32) = 1 << 64,
    B = 0,
}

#[inline(never)]
fn f(p: *mut i32, _e: E) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ok_arg_ref_wide_discriminant_inactive() {
    let mut x = 0;
    let p = &raw mut x;
    f(p, E::B);
    assert!(x == 1);
}
