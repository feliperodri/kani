// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The 8 bytes of a pointer copied to a buffer at an offset that is not a multiple of 8, and read
//! back unaligned: Miri keeps their provenance, but the checks keep tags by word, so the copied
//! bytes forget theirs and the access through the pointer read back fails as unsupported (no
//! undefined behavior under Miri).
use std::ptr;

#[kani::proof]
fn unsupported_copy_pointer_bytes_misaligned() {
    let mut x = 7u32;
    let p: *mut u32 = &mut x;
    let mut buf = [0u64; 3];
    let bytes = (&raw mut buf).cast::<u8>().wrapping_add(4);
    unsafe {
        ptr::copy_nonoverlapping((&raw const p).cast::<u8>(), bytes, 8);
        let q = bytes.cast::<*mut u32>().read_unaligned();
        *q = 8;
    }
}
