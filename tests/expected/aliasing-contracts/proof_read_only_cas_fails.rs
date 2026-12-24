// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint proof whose body does a compare-exchange that fails on a promoted value's read-only
//! memory, through a raw-pointer constant with the root tag of its allocation: even when it fails,
//! the compare-exchange needs writable memory, so it is undefined behavior for every caller (Miri:
//! UB in `main`), and the proof fails.

#![allow(clippy::all)]

use std::sync::atomic::{AtomicI32, Ordering};

const P: *const i32 = &4;

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn body(p: *const i32) -> i32 {
    let x = unsafe { *p };
    let a = unsafe { AtomicI32::from_ptr(P as *mut i32) };
    let _ = a.compare_exchange(99, 5, Ordering::Relaxed, Ordering::Relaxed);
    x
}

#[cfg(kani)]
#[kani::proof_for_contract(body)]
fn check_body() {
    let a: i32 = kani::any();
    let _ = unsafe { body(&raw const a) };
}

fn main() {
    let a = 3i32;
    let _ = unsafe { body(&raw const a) };
}
