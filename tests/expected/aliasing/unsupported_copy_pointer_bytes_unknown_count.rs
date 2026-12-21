// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `ok_copy_pointer_bytes` through `ptr::copy_nonoverlapping`, whose body copies a count of `u8`s
//! that it does not know: a byte copy by such a count forgets the tags of the object it writes
//! (copying tags for every byte buffer would cost more), so the access through the copied pointer
//! fails as unsupported (no undefined behavior under Miri).
use std::ptr;

#[kani::proof]
fn unsupported_copy_pointer_bytes_unknown_count() {
    let mut x = 7u32;
    let p: *mut u32 = &mut x;
    let mut s: *mut u32 = ptr::null_mut();
    unsafe {
        ptr::copy_nonoverlapping((&raw const p).cast::<u8>(), (&raw mut s).cast::<u8>(), 8);
        *s = 8;
    }
}
