// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `realloc` moves the pointer a heap block holds, with its provenance, to the new block: the
//! pointer read from the new block keeps its tag.
use std::alloc::{Layout, alloc, dealloc, realloc};

#[kani::proof]
fn ok_realloc_keeps_pointer() {
    let b = Box::new(7u8);
    unsafe {
        let l = Layout::from_size_align(8, 8).unwrap();
        let p = alloc(l) as *mut *const u8;
        assert!(!p.is_null());
        *p = &*b as *const u8;
        let q = realloc(p as *mut u8, l, 32) as *mut *const u8;
        assert!(!q.is_null());
        assert!(**q == 7);
        dealloc(q as *mut u8, Layout::from_size_align(32, 8).unwrap());
    }
}
