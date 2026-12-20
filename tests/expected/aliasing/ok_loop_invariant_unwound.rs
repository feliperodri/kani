// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A loop with an invariant, checked without `-Z loop-contracts`: CBMC unwinds the loop, and the
//! checks follow each iteration as any code, with no head and no check where an iteration ends.
//! The invariant mentions `x`, which `r` aliases: its closure is a specification, so the
//! reference to `x` it captures in each evaluation of the loop's condition accesses nothing.
//! `r` writes in every iteration, and the write through `p` comes after its last use.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
#[kani::unwind(4)]
fn ok_loop_invariant_unwound() {
    let mut x: u8 = 0;
    let p: *mut u8 = &raw mut x;
    let r: &mut u8 = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3 && x <= 3)]
    while i < 3 {
        *r = i;
        i += 1;
    }
    unsafe { *p = 7 };
    assert!(x == 7);
}
