// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! Undefined behavior with `kani::alias::above(&c, &r)` in a loop invariant while a shared reference `c`
//! to a `Cell`, derived from `r` and watched only in an exposure slot, is live: `r` is written
//! through a raw pointer (so it becomes Active), and each iteration reads through `r` and then
//! writes through the root pointer `q`, which disables `r`, so the second iteration's read is
//! undefined behavior. The predicate reads only the slots `W` and `T` and holds; Kani reports the
//! read. Miri: undefined behavior in the second iteration.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

use std::cell::Cell;

#[kani::proof]
fn above_cell_slot_ub() {
    let n: u8 = kani::any();
    let mut x = Cell::new(0u8);
    let q = &raw mut x;
    let r = unsafe { &mut *q };
    unsafe { r.as_ptr().write(1) };
    let c: &Cell<u8> = &*r;
    let _ = c.get();
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::above(&c, &r))]
    #[kani::loop_modifies(&i, q)]
    while i < n {
        let _v = r.get();
        unsafe { q.cast::<u8>().write(5) };
        i += 1;
    }
}
