// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Writing through `**pp` still loads `pp`, a foreign read for `child`.
#[kani::proof]
fn ub_deref_base_nested_write() {
    let mut x = 7u8;
    let mut y: *mut u8 = &mut x;
    let mut pp: *mut *mut u8 = &mut y;
    let child: *mut *mut *mut u8 = &mut pp;
    unsafe { *child = &mut y };
    unsafe { **pp = 5 };
    unsafe { *child = &mut y };
    assert_eq!(x, 5);
}
