// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! C's `memcpy`, called through a function pointer, writing through a pointer derived from a
//! shared reference. The checks see a foreign function's accesses only at a direct call, so a
//! pointer to it is a shim that fails as unsupported when called. This used to verify.

extern "C" {
    fn memcpy(d: *mut u8, s: *const u8, n: usize) -> *mut u8;
}

#[kani::proof]
fn ub_ffi_memcpy_fn_pointer() {
    let x = 0u8;
    let y = 7u8;
    let p = &x as *const u8 as *mut u8;
    let f: unsafe extern "C" fn(*mut u8, *const u8, usize) -> *mut u8 = memcpy;
    let f = std::hint::black_box(f);
    unsafe { f(p, &y, 1) };
}
