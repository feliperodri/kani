// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ub_refcell_slice_padding_reborrow`: the write through the other pointer is to the
//! last byte of the `RefCell<[u8]>`'s value, a cell, so the reborrow is fine. Miri (Tree Borrows):
//! no UB.
use std::cell::RefCell;

#[kani::proof]
fn ok_refcell_slice_value_write() {
    let mut buf = [0u64; 2];
    let p = &raw mut buf as *mut u8;
    let r: &RefCell<[u8]> =
        unsafe { &*(std::ptr::slice_from_raw_parts_mut(p, 3) as *const RefCell<[u8]>) };
    unsafe { *p.add(10) = 1 };
    let r2: &RefCell<[u8]> = &*r;
    assert!(r2.borrow()[2] == 1);
}
