// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// `ub_box_from_raw_then_raw_write`, with the read through the Box in a function that takes
// `&Box<i32>`: the function's entry retag protects the reference to the Box, not the Box's own
// pointer, which only the library's retag at `Box::from_raw` covers.
use std::alloc::{Layout, alloc};

#[inline(never)]
fn read(b: &Box<i32>) -> i32 {
    **b
}

#[kani::proof]
fn ub_box_from_raw_read_in_callee() {
    unsafe {
        let raw = alloc(Layout::new::<i32>()) as *mut i32;
        raw.write(0);
        let b = Box::from_raw(raw);
        *raw = 5;
        assert_eq!(read(&b), 5);
    }
}
