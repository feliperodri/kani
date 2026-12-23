// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop invariant whose callee writes `x` through the raw pointer `p`: a specification with an
//! effect, which the program never runs. Kani's executions would run the write, so the function
//! fails closed (the program reads `r` after the loop, which no write of the program invalidates).
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

#[inline(never)]
fn poke(p: *mut u8) -> bool {
    unsafe { *p = 0 };
    true
}

#[cfg_attr(kani, kani::proof)]
fn unsupported_loop_invariant_writes_through_raw() {
    let mut x = 0u8;
    let p = &raw mut x;
    let r: &u8 = unsafe { &*p };
    let mut i: usize = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 2 && poke(p)))]
    while i < 2 {
        i += 1;
    }
    let v: u8 = *r;
    let _ = v;
}

fn main() {
    unsupported_loop_invariant_writes_through_raw();
}
