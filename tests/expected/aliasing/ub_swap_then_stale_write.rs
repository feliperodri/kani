// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// `mem::swap` swaps with typed copies, which Miri validates under the default retag mode: the
// reference `a` held moves to `b` with a new tag, a child of its old one. A write through a raw
// copy of the old tag disables it, and the write through `b` is undefined behavior.
#[kani::proof]
fn ub_swap_then_stale_write() {
    let mut x = 0i32;
    let mut y = 0i32;
    let mut a: &mut i32 = &mut x;
    let mut b: &mut i32 = &mut y;
    let raw_a = a as *mut i32;
    std::mem::swap(&mut a, &mut b);
    unsafe { *raw_a = 1 };
    *b = 2;
    *a = 3;
}
