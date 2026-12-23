// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `SeqCst` atomic load of a thread-local without interior mutability, which `thread_local!` with
//! a `const` initializer makes an immutable `#[thread_local]` static. rustc interns it as
//! immutable, but Miri gives each thread a copy of it in writable memory, so the load is no
//! undefined behavior (Miri, Tree Borrows: no UB): the atomic load's check of read-only memory
//! passes. The checks do not know the tag of a thread-local's pointer, so the access itself cannot
//! be checked, and that is the only check that fails (`** 1 of`).
use std::sync::atomic::{AtomicI32, Ordering};

thread_local! {
    static TL: i32 = const { 5 };
}

fn atomic_at(p: *const i32) -> &'static AtomicI32 {
    unsafe { AtomicI32::from_ptr(p as *mut i32) }
}

#[kani::proof]
fn unsupported_atomic_seqcst_load_thread_local_const() {
    TL.with(|x| assert!(atomic_at(x).load(Ordering::SeqCst) == 5));
}
