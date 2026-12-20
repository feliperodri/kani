// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! An `Acquire` atomic load of an element of a promoted array that a static's initial data refers
//! to, through a raw pointer made from the place. Miri (Tree Borrows): UB, "non-relaxed atomic load operations cannot be performed on read-only
//! memory".
use std::sync::atomic::{AtomicI32, Ordering};

static SR2: &[i32; 2] = &[1, 2];

#[kani::proof]
fn ub_atomic_acquire_load_static_ref_array_elem() {
    let a = unsafe { AtomicI32::from_ptr(&raw const SR2[1] as *mut i32) };
    assert!(a.load(Ordering::Acquire) == 2);
}
