// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop invariant whose callee writes `x` through the raw pointer `p`, a specification with a
//! side effect, which the program never runs: it does not invalidate `r`, which the program reads
//! after the loop.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn poke(p: *mut u8) -> bool {
    unsafe { *p = 0 };
    true
}

#[kani::proof]
fn ok_loop_invariant_writes_through_raw() {
    let mut x = 0u8;
    let p = &raw mut x;
    let r: &u8 = unsafe { &*p };
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2 && poke(p))]
    while i < 2 {
        i += 1;
    }
    let v: u8 = *r;
    let _ = v;
}
