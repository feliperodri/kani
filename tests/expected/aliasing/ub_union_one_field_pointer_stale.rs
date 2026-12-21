// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A union whose one field is a raw pointer made from a mutable reference: a write through the
//! reference's parent disables it, so the write through the union's pointer is undefined behavior.
union Slot {
    p: *mut i32,
}

#[kani::proof]
fn ub_union_one_field_pointer_stale() {
    let mut x = 0i32;
    let base = &raw mut x;
    let s = Slot { p: unsafe { &mut *base } };
    unsafe {
        *base = 1;
        *s.p = 2;
    }
}
