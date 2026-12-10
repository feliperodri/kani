// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! C's `memcpy`, called through a function pointer, copies a pointer derived from a shared
//! reference over a pointer derived from a mutable one; the write through the copy is the UB.
//! Unchecked, the call would also leave the old pointer's tag in shadow memory for the copied
//! pointer. The call fails as unsupported. This used to verify.

extern "C" {
    fn memcpy(d: *mut u8, s: *const u8, n: usize) -> *mut u8;
}

#[kani::proof]
fn ub_ffi_fn_pointer_stale_tag() {
    let mut a = 0u8;
    let b = 0u8;
    let mut slot: *mut u8 = &mut a;
    let src: *mut u8 = &b as *const u8 as *mut u8;
    let f: unsafe extern "C" fn(*mut u8, *const u8, usize) -> *mut u8 = memcpy;
    let f = std::hint::black_box(f);
    unsafe {
        f(
            &mut slot as *mut *mut u8 as *mut u8,
            &src as *const *mut u8 as *const u8,
            std::mem::size_of::<*mut u8>(),
        );
        *slot = 1;
    }
}
