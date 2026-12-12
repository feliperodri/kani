// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The same as `ub_box_from_raw_then_raw_write` through `Box::from_non_null`.
use std::alloc::{Layout, alloc};
use std::ptr::NonNull;

#[kani::proof]
fn ub_box_from_non_null_then_raw_write() {
    unsafe {
        let raw = alloc(Layout::new::<i32>()) as *mut i32;
        raw.write(0);
        let b = Box::from_non_null(NonNull::new_unchecked(raw));
        *raw = 5;
        assert_eq!(*b, 5);
    }
}
