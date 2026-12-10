// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A reference created before the loop is activated, then each iteration creates a new child of
//! the raw pointer and writes it, which disables the older reference; using it after the loop is UB.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

#[cfg_attr(kani, kani::proof)]
fn ub_loop_older_ref_after() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let first = unsafe { &mut *p } as *mut u8;
    unsafe {
        *first = 1;
    }
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 2))]
    while i < 2 {
        let r = unsafe { &mut *p };
        *r = 2;
        i += 1;
    }
    unsafe {
        *first = 3;
    }
}

fn main() {
    ub_loop_older_ref_after()
}
