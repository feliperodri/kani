// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! An `Acquire` atomic load through a pointer in a static's initial data to an immutable static
//! without interior mutability, whose memory is read-only. Miri (Tree Borrows): UB, "non-relaxed atomic load operations cannot be performed on read-only
//! memory".
use std::sync::atomic::{AtomicU32, Ordering};

#[derive(Clone, Copy)]
struct P(*const i32);
unsafe impl Sync for P {}

static IMM: i32 = 5;
static SPI: P = P(&raw const IMM);

#[kani::proof]
fn ub_atomic_acquire_load_static_from_static_initial() {
    let a = unsafe { AtomicU32::from_ptr(SPI.0 as *mut u32) };
    assert!(a.load(Ordering::Acquire) == 5);
}
