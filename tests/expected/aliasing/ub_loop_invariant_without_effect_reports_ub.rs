// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! The program of `ub_loop_invariant_c_memset_fails_closed` with an invariant that has no effect:
//! `x` keeps the value 1 after the loop, as in the program, and Kani reports the undefined
//! behavior of the write through `r1` after a write through `r2`, which Miri reports at
//! `*r1 = 2`.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

fn body(n: u8, v: u8) {
    let mut x = v;
    let q = &raw mut x;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n))]
    #[cfg_attr(kani, kani::loop_modifies(&i, q))]
    while i < n {
        i += 1;
    }
    if x != 0 {
        let r1 = unsafe { &mut *q };
        let r2 = unsafe { &mut *q };
        *r2 = 1;
        *r1 = 2;
    }
}

#[cfg(kani)]
#[kani::proof]
fn harness() {
    body(kani::any(), 1)
}

fn main() {
    body(2, 1)
}
