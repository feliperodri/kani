// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! `kani::alias::above(&c, &r)` in a loop invariant, with `c` a shared reference to a `Cell`
//! derived from `r`. `c` can only be watched in an exposure slot, which the predicates do not
//! read: the slots `W` and `T` above `c` are above `r`, so the invariant holds. The loop
//! writes through `c`, then `r` writes. Miri: no undefined behavior.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

use std::cell::Cell;

#[kani::proof]
fn above_cell_slot() {
    let n: u8 = kani::any();
    let mut x = Cell::new(0u8);
    let q = &raw mut x;
    let r = unsafe { &mut *q };
    r.set(1);
    let c: &Cell<u8> = &*r;
    c.set(2);
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::above(&c, &r))]
    #[kani::loop_modifies(&i, q)]
    while i < n {
        c.set(i);
        i += 1;
    }
    r.set(3);
}
