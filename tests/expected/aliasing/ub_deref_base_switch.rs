// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Switching on `*p` loads `p`.
#[kani::proof]
fn ub_deref_base_switch() {
    let x = 7u8;
    let mut p: &u8 = &x;
    let child: *mut &u8 = &mut p;
    unsafe { *child = &x };
    let value = match *p {
        7 => 1u8,
        _ => 2u8,
    };
    unsafe { *child = &x };
    assert_eq!(value, 1);
}
