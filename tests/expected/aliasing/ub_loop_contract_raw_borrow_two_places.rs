// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract that passes `q`, a raw borrow of `x` or of `z`, to a function that writes
//! through it. A local that holds raw borrows of two places names no single object among the
//! loop's roots; when `q` borrows `x`, the write invalidates `r`, and the read through `r` after
//! the loop is undefined behavior.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn poke(p: *mut u8) -> bool {
    unsafe { *p = 0 };
    true
}

#[kani::proof]
fn ub_loop_contract_raw_borrow_two_places() {
    let mut x = 0u8;
    let mut z = 1u8;
    let r: &u8 = unsafe { &*(&raw mut x) };
    let q: *mut u8 = if kani::any() { &raw mut x } else { &raw mut z };
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        let _ = poke(q);
        i += 1;
    }
    let v: u8 = *r;
    let _ = (v, z);
}
