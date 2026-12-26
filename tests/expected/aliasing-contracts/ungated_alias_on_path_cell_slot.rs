// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! `kani::alias::on_path(&r)` in a loop invariant while a shared reference `c` to a `Cell`, derived
//! from `r`, is live. A `Cell` can only be watched in an exposure slot, which the predicates do not
//! read (they read the slots `W` and `T`), so `c` does not make the invariant false: it holds
//! where the loop starts and where each iteration ends. The loop reads through `c`, then `r`
//! writes. Miri: no undefined behavior.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

use std::cell::Cell;

#[kani::proof]
fn on_path_cell_slot() {
    let n: u8 = kani::any();
    let mut x = Cell::new(0u8);
    let q = &raw mut x;
    let r = unsafe { &mut *q };
    let c: &Cell<u8> = &*r;
    let _ = c.get();
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::on_path(&r))]
    #[kani::loop_modifies(&i)]
    while i < n {
        let _v = c.get();
        i += 1;
    }
    r.set(3);
}
