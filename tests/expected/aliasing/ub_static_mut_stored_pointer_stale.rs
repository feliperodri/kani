// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A pointer stored in a `static mut` keeps its tag: after a write through its parent disables
//! it, writing through the pointer loaded from the static is undefined behavior.
static mut P: *mut i32 = std::ptr::null_mut();

#[kani::proof]
fn ub_static_mut_stored_pointer_stale() {
    let mut x = 0;
    let base = &raw mut x;
    unsafe {
        P = &mut *base;
        *base = 1;
        *P = 2;
    }
}
