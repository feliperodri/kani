// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint proof whose body reads the second element (offset 4) of a static array of atomics
//! through a pointer argument that its footprint does not name. The static has interior
//! mutability, so it is writable: a caller can hold a protected mutable reference to the element
//! that it wrote, and then the body's read is undefined behavior, as Miri reports for `main`, which
//! is that caller. The proof keeps every caller's state at every byte of the static, and fails.

#![allow(clippy::all)]

use std::sync::atomic::AtomicI32;

static AA: [AtomicI32; 2] = [AtomicI32::new(0), AtomicI32::new(0)];

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn body(p: *const i32, q: *const i32) -> i32 {
    unsafe { *p }.wrapping_add(unsafe { *q })
}

#[cfg(kani)]
#[kani::proof_for_contract(body)]
fn check_body() {
    let elem: *const i32 = AA[1].as_ptr() as *const i32;
    let _ = unsafe { body(elem, elem) };
}

fn caller(x: &mut i32, p: *const i32, q: *const i32) -> i32 {
    *x = 5;
    unsafe { body(p, q) }
}

fn main() {
    let w: *mut i32 = AA[1].as_ptr();
    let x: &mut i32 = unsafe { &mut *w };
    let _ = caller(x, w, w);
}
