// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A union with two fields that have bytes, written as a raw pointer and read as a reference: the
//! checks track no pointer in such a union (no path follows a field read as another), so the access
//! through the reference fails as unsupported (no undefined behavior under Miri).
union Pun {
    p: *const u8,
    r: Option<&'static u8>,
}

#[kani::proof]
fn unsupported_union_two_fields_punned_reference() {
    static X: u8 = 9;
    let u = Pun { p: &X };
    let r = unsafe { u.r }.unwrap();
    assert!(*r == 9);
}
