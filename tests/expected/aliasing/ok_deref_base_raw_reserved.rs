// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// `&raw const *p` reads `p` while `child` is still Reserved.
#[kani::proof]
fn ok_deref_base_raw_reserved() {
    let x = 7u8;
    let mut p: &u8 = &x;
    let child: *mut &u8 = &mut p;
    let r: *const u8 = &raw const *p;
    unsafe { *child = &x };
    assert_eq!(unsafe { *r }, 7);
}
