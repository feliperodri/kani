// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A pointer stored and loaded back through a pointer that may be null keeps the tag of the
//! reference it comes from: the write through `x` disables that reference, and the write through
//! the loaded pointer after that is UB.

#[kani::proof]
fn ub_shadow_maybe_null_slot() {
    let mut x = 0u8;
    let mut slot: *mut u8 = core::ptr::null_mut();
    let pp: *mut *mut u8 = if kani::any() { &mut slot } else { core::ptr::null_mut() };
    if !pp.is_null() {
        let r = &mut x;
        unsafe { *pp = r };
        x = 1;
        let p = unsafe { *pp };
        unsafe { *p = 2 };
    }
}
