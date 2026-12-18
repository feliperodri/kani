// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function that writes through a raw pointer to the memory its shared reference argument
//! covers, then reads through the reference: the write breaks the reference's protector. The
//! function writes, so its entry retag keeps its tag and protector.

#[inline(never)]
fn read_after_write(a: &i32, b: *mut i32) -> i32 {
    unsafe { *b = 1 };
    *a
}

#[kani::proof]
fn ub_read_only_callee_write_through_other_ptr() {
    let mut x = 0;
    let p = &raw mut x;
    let r = unsafe { &*p };
    let _ = read_after_write(r, p);
}
