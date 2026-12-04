// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Reading `pp` through `child` itself is a local access: `child` stays writable.
#[kani::proof]
fn ok_deref_base_via_child() {
    let x = 7u8;
    let inner = &x;
    let mut pp: &&u8 = &inner;
    let child: *mut &&u8 = &mut pp;
    unsafe { *child = &inner };
    let value = unsafe { ***child };
    unsafe { *child = &inner };
    assert_eq!(value, 7);
}
