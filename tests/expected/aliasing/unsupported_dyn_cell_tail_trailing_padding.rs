// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! An `UnsafeCell<dyn Tr>` after a `u32`, with a `u8` behind the trait object: the value is 8
//! bytes, the cell is byte 4 and bytes 5..8 are trailing padding, which the checks do not tell
//! apart without the type behind the trait object, so creating the shared reference cannot be
//! checked. Miri (Tree Borrows): UB, the reborrow at offset 6 (padding, frozen) after a foreign
//! write there is forbidden.
use std::cell::UnsafeCell;

trait Tr {}
impl Tr for u8 {}

struct W<T: ?Sized> {
    a: u32,
    c: UnsafeCell<T>,
}

#[kani::proof]
fn unsupported_dyn_cell_tail_trailing_padding() {
    let mut x: W<u8> = W { a: 0, c: UnsafeCell::new(0) };
    let p = &raw mut x;
    let r: &W<dyn Tr> = unsafe { &*(p as *mut W<dyn Tr>) };
    assert!(std::mem::size_of_val(r) == 8);
    unsafe { *(p as *mut u8).add(6) = 1 };
    let r2: &W<dyn Tr> = &*r;
    std::hint::black_box(r2.a);
}
