// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract stores a pointer in a struct and calls a function that loads it and
//! writes through it: the stored pointer is a write use, and the shared reference that the write
//! invalidates is undefined behavior to read after the loop.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
struct Holder {
    p: *mut u8,
}
#[inline(never)]
fn poke(h: &Holder) {
    unsafe { *h.p = 7 };
}
#[kani::proof]
fn ub_loop_contract_stored_pointer_written_by_callee() {
    let mut a: [u8; 4] = [1, 2, 3, 4];
    let p = &raw mut a as *mut u8;
    let r = unsafe { &*p.add(1) };
    let mut h = Holder { p: std::ptr::null_mut() };
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        h.p = unsafe { p.add(i) };
        poke(&h);
        i += 1;
    }
    let _v = *r;
}
