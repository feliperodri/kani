// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A compare-exchange that succeeds through a pointer derived from a shared reference to writable
//! memory: a write through a frozen reference, undefined behavior (Miri: UB).

#![allow(invalid_reference_casting)]

use std::sync::atomic::{AtomicI32, Ordering};

#[cfg_attr(kani, kani::proof)]
fn main() {
    let x = 5i32;
    let r = &x;
    let a = unsafe { AtomicI32::from_ptr(r as *const i32 as *mut i32) };
    let _ = a.compare_exchange(5, 6, Ordering::Relaxed, Ordering::Relaxed);
    let _ = *r;
}
