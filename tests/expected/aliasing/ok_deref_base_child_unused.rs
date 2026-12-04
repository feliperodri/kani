// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The read of `pp` freezes `child`, which is never used again.
#[kani::proof]
fn ok_deref_base_child_unused() {
    let x = 7u8;
    let inner = &x;
    let mut pp: &&u8 = &inner;
    let child: *mut &&u8 = &mut pp;
    unsafe { *child = &inner };
    // Freezes `child`, which is never used again.
    let value = **pp;
    assert_eq!(value, 7);
}
