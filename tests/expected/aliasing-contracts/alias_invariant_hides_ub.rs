// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! An invariant `kani::alias::usable_wr(&r)` of a loop that reads through `r` and then writes
//! through the root, which disables `r`: the second iteration's read is undefined behavior. The
//! loop contract assumes the invariant before the checks havoc their state at the head, where
//! their state is the one after the first iteration; the checks check the predicate themselves
//! where each iteration ends, and it fails.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn invariant_hides_ub() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let q = &raw mut x;
    let r = unsafe { &mut *q };
    *r = 1;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_wr(&r))]
    #[kani::loop_modifies(&i, q)]
    while i < n {
        let _v = *r;
        unsafe { *q = 5 };
        i += 1;
    }
}
