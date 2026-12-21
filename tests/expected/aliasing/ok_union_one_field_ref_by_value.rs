// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A union whose one field is a reference, passed by value: Miri retags nothing inside a union, so
//! the callee reads through the tag the caller's reference had.
union HiddenRef {
    r: &'static i32,
}

fn read(h: HiddenRef) -> i32 {
    unsafe { *h.r }
}

#[kani::proof]
fn ok_union_one_field_ref_by_value() {
    static X: i32 = 5;
    let h = HiddenRef { r: &X };
    assert!(read(h) == 5);
}
