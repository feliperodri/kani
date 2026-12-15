// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `mem::swap` of two bytes: Kani compiles the fallback body of `typed_swap_nonoverlapping`,
//! which accesses both values through the pointers it is passed, with their tags.

#[kani::proof]
fn ok_swap_bytes() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    let (x, y) = (a, b);
    std::mem::swap(&mut a, &mut b);
    assert!(a == y && b == x);
}
