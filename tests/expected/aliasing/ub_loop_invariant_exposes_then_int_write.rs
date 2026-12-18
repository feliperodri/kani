// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop invariant whose callee exposes `p`, which the program itself never exposes. After the
//! loop, a write through a pointer made from `p`'s address needs an exposed tag: undefined
//! behavior, since the program never runs the invariant.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn expose_it(p: *const u8) -> bool {
    p as usize != 0
}

#[kani::proof]
fn ub_loop_invariant_exposes_then_int_write() {
    let mut x = 0u8;
    let p = &raw mut x;
    let addr = p.addr();
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2 && expose_it(p))]
    while i < 2 {
        i += 1;
    }
    let q = addr as *mut u8;
    unsafe { *q = 1 };
}
