// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract loads read-only memory atomically with `SeqCst` in each iteration, through
//! a pointer in a static's initial data to a promoted constant. Miri (Tree Borrows): UB, "non-relaxed atomic load operations cannot be performed on read-only
//! memory".
#![feature(stmt_expr_attributes, proc_macro_hygiene)]
use std::sync::atomic::{AtomicI32, Ordering};

#[derive(Clone, Copy)]
struct P(*const i32);
unsafe impl Sync for P {}

static SP: P = P(&7);

#[kani::proof]
fn ub_atomic_seqcst_load_in_loop_contract() {
    let n: u8 = kani::any_where(|n: &u8| *n <= 3);
    let a = unsafe { AtomicI32::from_ptr(SP.0 as *mut i32) };
    let mut i: u8 = 0;
    let mut s: i32 = 0;
    #[kani::loop_invariant(i <= n)]
    #[kani::loop_modifies(&i, &s)]
    while i < n {
        s = s.wrapping_add(a.load(Ordering::SeqCst));
        i += 1;
    }
    let _ = s;
}
