// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Reading the discriminant of `*p` loads `p`.
#[kani::proof]
fn ub_deref_base_discriminant() {
    let o = Some(7u8);
    let mut p: &Option<u8> = &o;
    let child: *mut &Option<u8> = &mut p;
    unsafe { *child = &o };
    let is_some = matches!(*p, Some(_));
    unsafe { *child = &o };
    assert!(is_some);
}
