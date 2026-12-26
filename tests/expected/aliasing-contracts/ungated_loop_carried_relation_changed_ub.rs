// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A loop with a contract carries `a`, the root pointer `p` where the loop starts, and sets it to
//! `mp`, a raw pointer of the `&mut` `m`; it accesses nothing. After the loop the write through
//! `p` disables `m`, and the write through `a` (that is, `mp`) is undefined behavior (Miri, Tree
//! Borrows). Where the iteration ends, `a` is below the slot watching `m`, which `p` is not: the
//! relation between the two that the head assumes changed, and that check fails closed, next to
//! the report of the write.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

fn body() {
    let mut x = 0u8;
    let p: *mut u8 = &raw mut x;
    let m: &mut u8 = unsafe { &mut *p };
    let mp: *mut u8 = m as *mut u8;
    let mut a: *mut u8 = p;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2 && core::ptr::eq(a as *const u8, p as *const u8))]
    #[kani::loop_modifies(&i, &a)]
    while i < 2 {
        a = mp;
        i += 1;
    }
    unsafe { *p = 5 };
    unsafe { *a = 6 };
}

#[kani::proof]
fn harness() {
    body();
}
