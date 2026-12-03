// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! As `ub_ffi_memcpy_fn_pointer`, with the function pointer in a constant: its address comes
//! from the constant's value, not from a cast in the harness. This used to verify.

extern "C" {
    fn memcpy(d: *mut u8, s: *const u8, n: usize) -> *mut u8;
}

const COPY: unsafe extern "C" fn(*mut u8, *const u8, usize) -> *mut u8 = memcpy;

#[kani::proof]
fn ub_ffi_memcpy_fn_pointer_const() {
    let x = 0u8;
    let y = 7u8;
    let p = &x as *const u8 as *mut u8;
    unsafe { COPY(p, &y, 1) };
}
