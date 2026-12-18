// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function whose callee writes through a raw pointer to the memory the function's shared
//! reference argument covers: the write breaks the reference's protector. The check reads the
//! callees too, so the function keeps its entry tags and protectors.

#[inline(never)]
fn write_one(b: *mut i32) {
    unsafe { *b = 1 };
}

#[inline(never)]
fn outer(a: &i32, b: *mut i32) -> i32 {
    write_one(b);
    *a
}

#[kani::proof]
fn ub_read_only_callee_nested_write() {
    let mut x = 0;
    let p = &raw mut x;
    let a = unsafe { &*p };
    let _ = outer(a, p);
}
