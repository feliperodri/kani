// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Pointers to a foreign function, from a cast and from a constant, are created and compared but
//! never called; the function is called directly. Only a call through the pointer fails as
//! unsupported, so this verifies.

extern "C" {
    fn memcpy(d: *mut u8, s: *const u8, n: usize) -> *mut u8;
}

type Copy = unsafe extern "C" fn(*mut u8, *const u8, usize) -> *mut u8;
const COPY: Copy = memcpy;

#[kani::proof]
fn ok_ffi_fn_pointer_uncalled() {
    let f: Copy = memcpy;
    let f = std::hint::black_box(f);
    let _same = std::hint::black_box(f as usize == COPY as usize);
    let mut x = [0u8; 2];
    let y = [1u8, 2];
    unsafe { memcpy(x.as_mut_ptr(), y.as_ptr(), 2) };
    assert!(x == y);
}
