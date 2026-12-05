// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! C's `memcpy` called through a function pointer on valid pointers: the checks cannot see the
//! callee's accesses, so the call fails as unsupported instead of verifying.

extern "C" {
    fn memcpy(d: *mut u8, s: *const u8, n: usize) -> *mut u8;
}

#[kani::proof]
fn ok_ffi_memcpy_fn_pointer() {
    let mut x = [0u8; 2];
    let y = [1u8, 2];
    let f: unsafe extern "C" fn(*mut u8, *const u8, usize) -> *mut u8 = memcpy;
    let f = std::hint::black_box(f);
    unsafe { f(x.as_mut_ptr(), y.as_ptr(), 2) };
    assert!(x == y);
}
