// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint proof whose body reads a static with interior mutability that its footprint does
//! not name. Its memory is writable, not read-only: a caller can hold a protected mutable reference
//! to it that it wrote, and then the body's read is undefined behavior, as Miri reports for `main`,
//! which is that caller. The proof fails.

#![allow(invalid_reference_casting, clippy::all)]

use std::sync::atomic::{AtomicI32, Ordering};

static A: AtomicI32 = AtomicI32::new(4);

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn body(p: *const i32) -> i32 {
    unsafe { *p }.wrapping_add(A.load(Ordering::Relaxed))
}

#[cfg(kani)]
#[kani::proof_for_contract(body)]
fn check_body() {
    let a: i32 = kani::any();
    let _ = unsafe { body(&raw const a) };
}

fn caller(x: &mut AtomicI32, a: *const i32) -> i32 {
    *x.get_mut() = 5;
    unsafe { body(a) }
}

fn main() {
    let a = 3i32;
    let _ = caller(unsafe { &mut *(&raw const A as *mut AtomicI32) }, &raw const a);
}
