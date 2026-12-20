// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ub_atomic_seqcst_load_promoted_from_static_initial` with writable memory: a `SeqCst`
//! load through a pointer in a static's initial data to a static with interior mutability, whose
//! memory is writable. Miri (Tree Borrows): no UB.
use std::sync::atomic::{AtomicI32, Ordering};

#[derive(Clone, Copy)]
struct P(*const i32);
unsafe impl Sync for P {}

static A: AtomicI32 = AtomicI32::new(7);
static PA: P = P(&raw const A as *const i32);

#[kani::proof]
fn ok_atomic_seqcst_load_interior_mut_static_from_static_initial() {
    let a = unsafe { AtomicI32::from_ptr(PA.0 as *mut i32) };
    assert!(a.load(Ordering::SeqCst) == 7);
}
