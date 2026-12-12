// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// `transmute::<*mut i32, Box<i32>>`: Miri retags the Box at the transmute (validation at the
// destination type, under the default retag mode), so a write through the raw pointer disables
// the Box's tag, and the read through the Box is undefined behavior. Boxes, unlike `&mut`
// references, get no implicit reborrow that would retag them anyway.
use std::alloc::{Layout, alloc};

#[kani::proof]
fn ub_box_transmute_then_raw_write() {
    unsafe {
        let raw = alloc(Layout::new::<i32>()) as *mut i32;
        raw.write(0);
        let b: Box<i32> = std::mem::transmute(raw);
        *raw = 5;
        assert_eq!(*b, 5);
    }
}
