// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A `Box` through `std::hint::black_box`: Miri retags the Box when the function starts and when
//! the intrinsic copies it, so the result is a child of the Box's tag. The write through `raw`,
//! derived from the Box before the call, disables it, and the write through the result is UB.

#[kani::proof]
fn ub_black_box_box_stale() {
    let mut b = Box::new(0i32);
    let raw: *mut i32 = &mut *b;
    let mut b2 = std::hint::black_box(b);
    unsafe { *raw = 1 };
    *b2 = 2;
}
