// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint proof whose body does a `SeqCst` load of a thread-local without interior
//! mutability. Each thread has its own copy of it in writable memory, so it is not read-only: the
//! load is no undefined behavior (Miri, Tree Borrows: none in `main`), and the proof keeps every
//! caller's state there. Kani cannot check the access (the thread-local's pointer has no tag it knows), which is
//! the proof's only failing check.

#![feature(thread_local)]
#![allow(clippy::all)]

use std::sync::atomic::{AtomicI32, Ordering};

#[thread_local]
static T: i32 = 4;

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn body(p: *const i32) -> i32 {
    let t = unsafe { AtomicI32::from_ptr(&raw const T as *mut i32) };
    unsafe { *p }.wrapping_add(t.load(Ordering::SeqCst))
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
