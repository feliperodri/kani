// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop invariant that uses `prev` makes the loop's body a closure, which each iteration calls
//! through a reference made only for the call. The loop never accesses `x`, so the read through
//! `r` after the loop is allowed: the reference to the closure names the closure's object among the
//! loop's roots, not every allocation.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ok_call_arg_reborrow_loop_body_closure() {
    let x: u8 = 7;
    let r: &u8 = &x;
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 3 && (i == 0 || (prev(i) < 3 && prev(i) + 1 == i)))]
    while i < 3 {
        i += 1;
    }
    let v: u8 = *r;
    assert!(v == 7);
}
