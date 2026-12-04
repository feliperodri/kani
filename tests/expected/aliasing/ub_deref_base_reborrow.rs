// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Creating `&*p` loads `p` even though the new reference is never used.
#[kani::proof]
fn ub_deref_base_reborrow() {
    let x = 7u8;
    let mut p: &u8 = &x;
    let child: *mut &u8 = &mut p;
    unsafe { *child = &x };
    let _r: &u8 = &*p;
    unsafe { *child = &x };
}
