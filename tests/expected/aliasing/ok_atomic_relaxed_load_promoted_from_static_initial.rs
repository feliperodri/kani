// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ub_atomic_seqcst_load_promoted_from_static_initial`: a `Relaxed` atomic load of a
//! pointer-sized (or smaller) value needs no writable memory, so it may read a promoted constant.
//! Miri (Tree Borrows): no UB.
use std::sync::atomic::{AtomicI32, Ordering};

#[derive(Clone, Copy)]
struct P(*const i32);
unsafe impl Sync for P {}

static SP: P = P(&7);

#[kani::proof]
fn ok_atomic_relaxed_load_promoted_from_static_initial() {
    let a = unsafe { AtomicI32::from_ptr(SP.0 as *mut i32) };
    assert!(a.load(Ordering::Relaxed) == 7);
}
