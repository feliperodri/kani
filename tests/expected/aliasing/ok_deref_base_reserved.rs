// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// `child` was never written: the foreign read keeps it Reserved, and it can be written later.
#[kani::proof]
fn ok_deref_base_reserved() {
    let x = 7u8;
    let inner = &x;
    let mut pp: &&u8 = &inner;
    let child: *mut &&u8 = &mut pp;
    // `child` is still Reserved: the read of `pp` below leaves it writable.
    let value = **pp;
    unsafe { *child = &inner };
    assert_eq!(value, 7);
}
