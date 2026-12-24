// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint proof whose body reads an atomic through the pointer in a static's initial value:
//! the static's own memory is read-only, but the atomic it points to has interior mutability, so
//! its memory is writable, and a caller can hold a protected mutable reference to it that it
//! wrote. Then the body's read is undefined behavior, as Miri reports for `main`, which is that
//! caller. The proof fails.

#![allow(invalid_reference_casting, clippy::all)]

use std::sync::atomic::{AtomicI32, Ordering};

static A: AtomicI32 = AtomicI32::new(4);
static S: &AtomicI32 = &A;

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn body(p: *const i32) -> i32 {
    unsafe { *p }.wrapping_add(S.load(Ordering::Relaxed))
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
    let target: *const AtomicI32 = S;
    let _ = caller(unsafe { &mut *(target as *mut AtomicI32) }, &raw const a);
}
