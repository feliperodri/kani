// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! The control of `loop_carried_frozen_parent`: the write through the carried pointer comes
//! before the read through its parent.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn chain_then_parent_read() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let p = &raw mut x;
    let mut last: *mut u8 = p;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && core::ptr::eq(last as *const u8, p as *const u8))]
    #[kani::loop_modifies(&i, &last, &x)]
    while i < n {
        let t = unsafe { &mut *last };
        if i == 0 {
            *t = 1;
        }
        last = t as *mut u8;
        i += 1;
    }
    unsafe { *last = 2 };
    let _v = unsafe { *p };
}
