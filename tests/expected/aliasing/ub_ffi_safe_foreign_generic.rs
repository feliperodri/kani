// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `safe` foreign function passed as a generic `FnOnce`: rustc calls it from the shim of
//! `FnOnce::call_once`, whose body calls `memset` directly, so the checks see its write through a
//! pointer derived from a shared reference.

unsafe extern "C" {
    safe fn memset(p: *mut u8, c: i32, n: usize) -> *mut u8;
}

#[inline(never)]
fn apply<F: FnOnce(*mut u8, i32, usize) -> *mut u8>(f: F, p: *mut u8) {
    f(p, 7, 1);
}

#[kani::proof]
fn ub_ffi_safe_foreign_generic() {
    let x = 0u8;
    let p = &x as *const u8 as *mut u8;
    apply(memset, p);
}
