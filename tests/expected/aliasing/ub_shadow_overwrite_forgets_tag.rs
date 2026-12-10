// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A pointer slot overwritten with an integer holds no tag anymore: the pointer read back has the
//! provenance of the integer (a shared reference's), not the `&mut` that was stored before.

#[kani::proof]
fn ub_shadow_overwrite_forgets_tag() {
    let mut x = 1u8;
    let mut slot: *mut u8 = core::ptr::null_mut();
    let ps = &mut slot as *mut *mut u8;
    unsafe {
        *ps = &mut x;
        let addr = &x as *const u8 as usize;
        *(ps as *mut usize) = addr;
        **ps = 2;
    }
}
