// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function that stores through an atomic aliasing its shared reference argument: the store
//! breaks the reference's protector. An atomic store is a write, so the function keeps its entry
//! tags and protectors.

use std::sync::atomic::{AtomicI32, Ordering};

#[inline(never)]
fn store_then_read(a: &i32, at: &AtomicI32) -> i32 {
    at.store(1, Ordering::Relaxed);
    *a
}

#[kani::proof]
fn ub_read_only_callee_atomic_store() {
    let mut x = 0;
    let p = &raw mut x;
    let a = unsafe { &*p };
    let at = unsafe { &*(p as *const AtomicI32) };
    let _ = store_then_read(a, at);
}
