// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! When a function returns, Tree Borrows performs a write for each of its protected, written
//! arguments (the end of the protector). That write is foreign to a reference that the function
//! created lazily next to the argument: the reference is disabled, and using it is UB.
//! (Miri: tests/fail/tree_borrows/protector-write-lazy.rs, without the heap.)

#[inline(never)]
fn f(a: &mut i32, base: *mut i32) -> *mut i32 {
    *a = 0;
    *a = 42;
    // Reserved but not initialized at offset 0, initialized at offset 1.
    let lazy = unsafe { &mut *base.add(1) } as *mut i32;
    lazy.wrapping_sub(1)
}

#[kani::proof]
fn ub_protector_end_lazy_write() {
    let mut v = [0i32, 1];
    let base = v.as_mut_ptr();
    let a = unsafe { &mut *base };
    let funky = f(a, base);
    let _x = unsafe { *funky };
}
