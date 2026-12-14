// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A function returns a Box built by a transmute from a raw pointer: Miri retags it at the
// transmute and at the return. A write through the raw pointer afterwards disables its tag.
use std::alloc::{Layout, alloc};

#[inline(never)]
fn mk(raw: *mut i32) -> Box<i32> {
    unsafe { std::mem::transmute(raw) }
}

#[kani::proof]
fn ub_box_returned_then_raw_write() {
    unsafe {
        let raw = alloc(Layout::new::<i32>()) as *mut i32;
        raw.write(0);
        let b = mk(raw);
        *raw = 5;
        assert_eq!(*b, 5);
    }
}
