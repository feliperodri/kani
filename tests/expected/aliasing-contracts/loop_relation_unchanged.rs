// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A loop whose iterations do not touch the tracked memory, with a reference stored in a heap
//! cell before it: the head keeps the tags stored outside the clause targets.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn stored_before_loop() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let px = &raw mut x;
    let mut slot: [*mut u8; 1] = [px];
    let sp = &raw mut slot;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n)]
    #[kani::loop_modifies(&i)]
    while i < n {
        i += 1;
    }
    let q = unsafe { (*sp)[0] };
    unsafe { *q = 1 };
}
