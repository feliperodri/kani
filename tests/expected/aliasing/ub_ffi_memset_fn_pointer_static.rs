// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! C's `memset`, called through a table of function pointers in a static, writing through a
//! pointer derived from a shared reference. This used to verify.

extern "C" {
    fn memset(p: *mut u8, c: i32, n: usize) -> *mut u8;
}

static TABLE: [unsafe extern "C" fn(*mut u8, i32, usize) -> *mut u8; 1] = [memset];

#[kani::proof]
fn ub_ffi_memset_fn_pointer_static() {
    let x = 0u8;
    let p = &x as *const u8 as *mut u8;
    let i: usize = std::hint::black_box(0);
    unsafe { (TABLE[i])(p, 7, 1) };
}
