// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// `Box::from_raw` builds a Global Box from a raw pointer inside the library (an aggregate in
// `Box::from_raw_in`, then two returns), and Miri retags it there: the Box gets a child of the
// raw pointer's tag. A write through the raw pointer then disables the Box's tag, and the read
// through the Box is undefined behavior.
use std::alloc::{Layout, alloc};

#[kani::proof]
fn ub_box_from_raw_then_raw_write() {
    unsafe {
        let raw = alloc(Layout::new::<i32>()) as *mut i32;
        raw.write(0);
        let b = Box::from_raw(raw);
        *raw = 5;
        assert_eq!(*b, 5);
    }
}
