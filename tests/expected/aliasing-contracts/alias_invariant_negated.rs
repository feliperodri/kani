// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! An invariant that negates a predicate, `!kani::alias::usable_wr(&r)`, which holds: `r` is
//! disabled before the loop. The checks check each predicate as a clause of its own, so the
//! invariant fails; it must not hide the undefined behavior at `*s = 4` in the other allocation.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn invariant_negated() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let p = &raw mut x;
    let r = unsafe { &mut *p };
    *r = 1;
    unsafe { *p = 2 };
    let mut y = 0u8;
    let q = &raw mut y;
    let s = unsafe { &mut *q };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && !kani::alias::usable_wr(&r))]
    #[kani::loop_modifies(&i, q)]
    while i < n {
        unsafe { *q = 3 };
        i += 1;
    }
    *s = 4;
}
