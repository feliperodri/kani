// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reborrow through a reference that a write through its parent disabled reads the
//! referent's bytes outside its `UnsafeCell`s, even if the new reference is never used. Here the
//! cell is past the first 64 bytes, which the checks locate from the referent's type: creating the
//! reference is undefined behavior.
use std::cell::Cell;

#[repr(C)]
struct Big {
    a: [u8; 64],
    c: Cell<u8>,
}

#[kani::proof]
fn ub_cells_past_64_reborrow_disabled_tag() {
    let mut x = Big { a: [0; 64], c: Cell::new(0) };
    let p = &mut x as *mut Big;
    let r1: &mut Big = unsafe { &mut *p };
    unsafe { (*p).a[0] = 1 };
    let r2: &Big = &*r1;
    let _q = r2 as *const Big;
}
