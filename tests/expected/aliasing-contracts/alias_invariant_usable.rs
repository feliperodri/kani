// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A `&mut` written after a loop that holds a raw pointer into the same local, through which it
//! never writes (the branch is dead). The loop's roots let the head choose a state where the
//! `&mut` is disabled; the invariant `kani::alias::usable_wr(&r)`, which holds where the loop
//! starts and where each iteration ends, excludes it at the head.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn invariant_usable() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let q = &raw mut x;
    let r = unsafe { &mut *q };
    *r = 1;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_wr(&r))]
    #[kani::loop_modifies(&i)]
    while i < n {
        if i == 255 {
            unsafe { *q = 5 };
        }
        i += 1;
    }
    *r = 2;
}
