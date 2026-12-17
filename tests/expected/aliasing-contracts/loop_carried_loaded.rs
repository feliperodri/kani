// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! The carried pointer is loaded from memory in each iteration: the memory is not a target of
//! the loop modifies clause, so the head keeps the tag stored there.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn loaded_each_iteration() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let p = &raw mut x;
    let mut slot: *mut u8 = p;
    let holder = &raw mut slot;
    let mut cur: *mut u8 = p;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && core::ptr::eq(cur as *const u8, p as *const u8))]
    #[kani::loop_modifies(&i, &cur, &x)]
    while i < n {
        cur = unsafe { *holder };
        unsafe { *cur = i };
        i += 1;
    }
    unsafe { *cur = 5 };
}
