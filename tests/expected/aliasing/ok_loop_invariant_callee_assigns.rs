// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! As `ok_loop_invariant_callee_local_address`, with a loop body that writes `y`, which the loop's
//! modifies clause does not name: the check of the loop's writes fails.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

#[inline(never)]
fn mark(n: usize) -> bool {
    let mut local = n;
    let p = &raw mut local;
    unsafe { *p = 1 };
    local == 1
}

#[cfg_attr(kani, kani::proof)]
fn ok_loop_invariant_callee_assigns() {
    let mut i: usize = 0;
    let mut y: u8 = 0;
    assert!(mark(5));
    #[cfg_attr(kani, kani::loop_invariant(i <= 2 && mark(i)))]
    #[cfg_attr(kani, kani::loop_modifies(&i))]
    while i < 2 {
        y = 1;
        i += 1;
    }
    let _ = y;
}

fn main() {
    ok_loop_invariant_callee_assigns();
}
