// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Reading `*p` loads `p`, a foreign read for `child`, which freezes it.
#[kani::proof]
fn ub_deref_base_single() {
    let x = 7u8;
    let mut p: &u8 = &x;
    let child: *mut &u8 = &mut p;
    unsafe { *child = &x };
    let value = *p;
    unsafe { *child = &x };
    assert_eq!(value, 7);
}
