// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `ptr::copy` of one `*mut u8` (its count is a parameter of `ptr::copy`) moves the pointer, with
//! its provenance, into another array: the write through the original's parent disables it, so
//! the write through the copy is undefined behavior.
#[kani::proof]
fn ub_ptr_copy_pointer_stale() {
    let mut x = 0u8;
    let p = &raw mut x;
    let q = unsafe { &mut *p } as *mut u8;
    let src = [q];
    let mut dst = [core::ptr::null_mut::<u8>()];
    unsafe { core::ptr::copy(src.as_ptr(), dst.as_mut_ptr(), 1) };
    unsafe { *p = 1 };
    unsafe { *dst[0] = 2 };
}
