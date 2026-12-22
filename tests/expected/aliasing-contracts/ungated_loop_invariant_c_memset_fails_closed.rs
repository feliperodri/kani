// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options -Z loop-contracts --cbmc-args --object-bits 12
//! `ub_loop_invariant_c_memset_fails_closed` (in the aliasing tests) in the ungated mode of
//! footprint stubs: a loop invariant whose evaluation zeroes `x` through the C function `memset`,
//! which the program never evaluates, so that `x` keeps the value 1 after the loop and the branch
//! with undefined behavior runs (Miri reports it at `*r1 = 2`). The function fails closed.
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
