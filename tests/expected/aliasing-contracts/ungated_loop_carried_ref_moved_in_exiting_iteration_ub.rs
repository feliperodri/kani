// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A loop with a contract carries the shared reference `r`, at `buf[0]` at every head; the
//! iteration that leaves the loop (`break`) reborrows it at `buf[1]`, a read foreign to the
//! written `&mut` `m`, which it freezes, so the write through `m` after the loop is undefined
//! behavior (Miri, Tree Borrows). The loop's roots count a pointer it carries wherever the pointer
//! points, not only at its pointee where the loop starts, so the run that watches `m` keeps it
//! below the roots and reports the write. No check where an iteration ends follows the freeze, so
//! only that report fails the run.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

fn body() {
    let mut buf = [0u8; 2];
    let base: *mut u8 = &raw mut buf as *mut u8;
    let m: &mut u8 = unsafe { &mut *base.add(1) };
    *m = 1;
    let mut r: &u8 = unsafe { &*base };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 1 && core::ptr::eq(r as *const u8, base as *const u8))]
    #[kani::loop_modifies(&i, &r)]
    while i < 2 {
        let _v = *r;
        if i == 1 {
            r = unsafe { &*(r as *const u8).add(1) };
            let _w = *r;
            break;
        }
        i += 1;
    }
    *m = 2;
}

#[kani::proof]
fn harness() {
    body();
}
