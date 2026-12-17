// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! The body of a loop whose invariant uses `prev` is a closure that each iteration calls through a
//! reference made only for the call. The body writes `x` through the raw pointer `p`, which
//! invalidates `r`, made from `p` before the loop: the read through `r` after the loop is undefined
//! behavior.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ub_call_arg_reborrow_loop_body_closure_write() {
    let mut x: u8 = 7;
    let p = &raw mut x;
    let r: &u8 = unsafe { &*p };
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 3 && (i == 0 || (prev(i) < 3 && prev(i) + 1 == i)))]
    while i < 3 {
        unsafe { *p = 1 };
        i += 1;
    }
    let v: u8 = *r;
    let _ = v;
}
