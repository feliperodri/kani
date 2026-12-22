// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop invariant whose evaluation zeroes `x` through the C function `memset`. The program
//! never evaluates the invariant, so `x` keeps the value 1 after the loop, and the branch that
//! writes through `r1` after a write through `r2` runs: undefined behavior, which Miri reports
//! at `*r1 = 2`. Where Kani's executions ran the invariant's write, the branch was unreachable
//! and the harness verified; the function now fails closed.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

use std::ffi::c_void;

extern "C" {
    fn memset(s: *mut c_void, c: i32, n: usize) -> *mut c_void;
}

fn body(n: u8, v: u8) {
    let mut x = v;
    let q = &raw mut x;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n && { unsafe { memset(q as *mut c_void, 0, 1) }; true }))]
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
