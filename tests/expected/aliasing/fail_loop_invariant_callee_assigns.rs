// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! As `ok_loop_invariant_callee_local_address`, with a loop body that writes `y`, which the loop's
//! modifies clause does not name: the check of the loop's writes fails.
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
fn fail_loop_invariant_callee_assigns() {
    let mut i: usize = 0;
    let mut y: u8 = 0;
    assert!(mark(5));
    #[kani::loop_invariant(i <= 2 && mark(i))]
    #[kani::loop_modifies(&i)]
    while i < 2 {
        y = 1;
        i += 1;
    }
    let _ = y;
}
