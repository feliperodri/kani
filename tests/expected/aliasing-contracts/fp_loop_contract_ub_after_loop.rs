// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Undefined behavior after a loop with a contract, with footprint contracts on: a write through
//! a pointer derived from a shared reference (Miri: undefined behavior, "write access ... is
//! forbidden"). The harness fails with it.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]
#![allow(invalid_reference_casting)]

#[kani::proof]
fn ub_after_loop() {
    let mut x = [0u8; 4];
    let mut i = 0usize;
    #[kani::loop_invariant(i <= 4)]
    while i < 4 {
        x[i] = 1;
        i += 1;
    }
    let r = &x;
    let q = r as *const [u8; 4] as *mut u8;
    unsafe { *q = 2 };
    assert!(x[0] == 2);
}
