// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop invariant that calls `mark`, which takes the address of a local, and which the harness
//! also calls before the loop. CBMC's loop contract instrumentation gives the functions that the
//! program runs a parameter for the write set it checks; a call from the invariant, code it does
//! not instrument, passed no value for it, and `mark`'s records of its local through any pointer
//! made symbolic execution run out of memory. The invariant now calls a copy of `mark`.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn mark(n: usize) -> bool {
    let mut local = n;
    let p = &raw mut local;
    unsafe { *p = 1 };
    local == 1
}

#[kani::proof]
fn ok_loop_invariant_callee_local_address() {
    let mut i: usize = 0;
    assert!(mark(5));
    #[kani::loop_invariant(i <= 2 && mark(i))]
    #[kani::loop_modifies(&i)]
    while i < 2 {
        i += 1;
    }
    assert!(i == 2);
}
