// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! An iteration of a loop with a contract reads `buf[1]` through a raw pointer derived from `s`,
//! a shared reference to `buf[0]` (Tree Borrows allows the access outside `s`'s pointee); the read
//! is foreign to the written `&mut` `m` and freezes it, so the write through `m` after the loop
//! is undefined behavior (Miri, Tree Borrows). `s`'s root counts only at its pointee, so the head
//! keeps `m`'s slot as one that only the loop's own accesses reach; the check where the
//! iteration ends finds it changed and fails closed, the only check that fails.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

fn body() {
    let mut buf = [0u8; 2];
    let base: *mut u8 = &raw mut buf as *mut u8;
    let m: &mut u8 = unsafe { &mut *base.add(1) };
    *m = 1;
    let s: &u8 = unsafe { &*base };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i)]
    while i < 2 {
        let q = s as *const u8;
        let _v = unsafe { *q.add(1) };
        i += 1;
    }
    *m = 2;
}

#[kani::proof]
fn harness() {
    body();
}
