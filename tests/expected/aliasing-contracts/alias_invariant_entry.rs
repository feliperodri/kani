// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! An invariant `kani::alias::usable_wr(&r)` that is false where the loop starts: the write
//! through the root before the loop disables `r`. The checks check the predicate where the loop
//! starts, for an execution that runs the loop, and it fails.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn invariant_entry() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let q = &raw mut x;
    let r = unsafe { &mut *q };
    *r = 1;
    unsafe { *q = 2 };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_wr(&r))]
    #[kani::loop_modifies(&i)]
    while i < n {
        i += 1;
    }
    let _ = &r;
}
