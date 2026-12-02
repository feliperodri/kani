// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A pointer slot overwritten by a memory copy of an integer holds no tag anymore: the pointer read
//! back has the provenance of the integer (a shared reference's), not the `&mut` stored before.

#[kani::proof]
fn ub_shadow_copy_forgets_tag() {
    let mut x = 1u8;
    let mut slot: *mut u8 = core::ptr::null_mut();
    let ps = &mut slot as *mut *mut u8;
    unsafe {
        *ps = &mut x;
        let addr = &x as *const u8 as usize;
        core::ptr::copy_nonoverlapping(&addr as *const usize, ps as *mut usize, 1);
        **ps = 2;
    }
}
