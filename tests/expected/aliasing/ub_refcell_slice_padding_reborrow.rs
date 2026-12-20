// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `RefCell<[u8]>` of three bytes: the borrow flag (a cell) at 0..8, the value (a cell) at 8..11,
//! and trailing padding at 11..16, which is frozen. A write to the padding through another pointer
//! disables the shared reference there, and a reborrow is undefined behavior. Miri (Tree Borrows):
//! UB, the reborrow at offset 12 is forbidden.
use std::cell::RefCell;

#[kani::proof]
fn ub_refcell_slice_padding_reborrow() {
    let mut buf = [0u64; 2];
    let p = &raw mut buf as *mut u8;
    let r: &RefCell<[u8]> =
        unsafe { &*(std::ptr::slice_from_raw_parts_mut(p, 3) as *const RefCell<[u8]>) };
    assert!(std::mem::size_of_val(r) == 16);
    unsafe { *p.add(12) = 1 };
    let r2: &RefCell<[u8]> = &*r;
    std::hint::black_box(r2.try_borrow().is_ok());
}
