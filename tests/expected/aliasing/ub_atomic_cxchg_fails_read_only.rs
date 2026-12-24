// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A compare-exchange that fails, on a promoted value's read-only memory, through a raw-pointer
//! constant with the root tag of its allocation: the borrow rules treat a failing compare-exchange
//! as a read, but it needs writable memory, so it is undefined behavior whatever the pointer's tag
//! (Miri: UB, an atomic read-modify-write of read-only memory).

use std::sync::atomic::{AtomicI32, Ordering};

const P: *const i32 = &4;

#[cfg_attr(kani, kani::proof)]
fn main() {
    let a = unsafe { AtomicI32::from_ptr(P as *mut i32) };
    let _ = a.compare_exchange(99, 5, Ordering::Relaxed, Ordering::Relaxed);
}
