// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract calls a helper that writes through the pointer the loop passes it: the
//! pointer is a write root, and the shared reference that the write invalidates is undefined
//! behavior to read after the loop.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
#[inline(never)]
fn bump(p: *mut u8, i: usize) {
    unsafe { *p.add(i) = 7 };
}
#[kani::proof]
fn ub_loop_contract_callee_writes_through_argument() {
    let mut a: [u8; 4] = [1, 2, 3, 4];
    let p = &raw mut a as *mut u8;
    let r = unsafe { &*p.add(1) };
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        bump(p, i);
        i += 1;
    }
    let _v = *r;
}
