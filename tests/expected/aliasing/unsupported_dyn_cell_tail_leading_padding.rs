// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! An `UnsafeCell<dyn Tr>` after a `u8`: where the cell starts depends on the alignment of the
//! type behind the trait object (at 4 for a `u32`, with padding at 1..4), which the checks do not
//! follow, so creating the shared reference cannot be checked. Miri (Tree Borrows): UB, the
//! reborrow at offset 2 (padding, frozen) after a foreign write there is forbidden.
use std::cell::UnsafeCell;

trait Tr {}
impl Tr for u32 {}

struct W<T: ?Sized> {
    a: u8,
    c: UnsafeCell<T>,
}

#[kani::proof]
fn unsupported_dyn_cell_tail_leading_padding() {
    let mut x: W<u32> = W { a: 0, c: UnsafeCell::new(0) };
    let p = &raw mut x;
    let r: &W<dyn Tr> = unsafe { &*(p as *mut W<dyn Tr>) };
    unsafe { *(p as *mut u8).add(2) = 1 };
    let r2: &W<dyn Tr> = &*r;
    std::hint::black_box(r2.a);
}
