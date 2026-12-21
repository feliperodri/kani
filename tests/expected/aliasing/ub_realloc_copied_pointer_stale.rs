// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `realloc` moves the pointer a heap buffer holds, with its provenance, to the new buffer: the
//! write through its parent disables it, so the write through the pointer read from the new buffer
//! is undefined behavior. A new heap object never gives a pointer the root tag of a global's
//! initial value.
use std::alloc::{Layout, alloc, dealloc, realloc};

#[kani::proof]
fn ub_realloc_copied_pointer_stale() {
    let mut x = 0i32;
    let base = &raw mut x;
    unsafe {
        let l = Layout::from_size_align(8, 8).unwrap();
        let buf = alloc(l) as *mut *mut i32;
        assert!(!buf.is_null());
        *buf = &mut *base;
        let new = realloc(buf as *mut u8, l, 16) as *mut *mut i32;
        assert!(!new.is_null());
        *base = 1;
        **new = 2;
        dealloc(new as *mut u8, Layout::from_size_align(16, 8).unwrap());
    }
}
