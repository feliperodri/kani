// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract that passes `p`, a raw borrow of `x` made before the loop, to a
//! function that writes through it, which invalidates `r`: the read through `r` after the loop
//! is undefined behavior.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn poke(p: *mut u8) -> bool {
    unsafe { *p = 0 };
    true
}

#[kani::proof]
fn ub_loop_contract_raw_borrow_passed_to_writer() {
    let mut x = 0u8;
    let p = &raw mut x;
    let r: &u8 = unsafe { &*p };
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        let _ = poke(p);
        i += 1;
    }
    let v: u8 = *r;
    let _ = v;
}
