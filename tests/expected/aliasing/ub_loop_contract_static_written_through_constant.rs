// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract passes a constant pointer to a static to a function that writes through
//! it: the root tag is a write root, and the shared reference to the static that the write
//! invalidates is undefined behavior to read after the loop.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
static mut G: u8 = 0;
#[inline(never)]
fn bump(p: *mut u8) {
    unsafe { *p = 1 };
}
#[kani::proof]
fn ub_loop_contract_static_written_through_constant() {
    let r: &u8 = unsafe { &*(&raw const G) };
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        bump(&raw mut G);
        i += 1;
    }
    let _v = *r;
}
