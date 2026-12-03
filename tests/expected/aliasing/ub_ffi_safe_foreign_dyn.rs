// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `safe` foreign function called through `&dyn Fn`: the vtable holds the shim of `Fn::call`,
//! whose body calls `memset` directly, so the checks see its write through a pointer derived from
//! a shared reference.

unsafe extern "C" {
    safe fn memset(p: *mut u8, c: i32, n: usize) -> *mut u8;
}

#[kani::proof]
fn ub_ffi_safe_foreign_dyn() {
    let x = 0u8;
    let p = &x as *const u8 as *mut u8;
    let f: &dyn Fn(*mut u8, i32, usize) -> *mut u8 = &memset;
    let f = std::hint::black_box(f);
    f(p, 7, 1);
}
