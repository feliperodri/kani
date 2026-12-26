// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! An iteration of a loop with a contract activates, then disables, the permission of a mutable
//! reference with interior mutability at a byte outside its pointee: `r`, a `&mut [Cell<u8>; 2]`,
//! at `a[5]`, which the loop writes through a raw pointer derived from `r`. The roots of the loop's
//! writes do not cover that byte for `r`: a reference's root counts only at its pointee's bytes,
//! and the foreign write goes through `s`, a raw pointer with the allocation's root tag whose every
//! use is exact, so its writes activate only the slots above it (none). The head therefore keeps
//! `r`'s Reserved permission at `a[5]` as it was where the loop started, and only the check where
//! the iteration ends sees that the iteration lost it. `r` is read at `a[5]` after the loop: Miri
//! reports undefined behavior there (Stacked Borrows at the first write outside `r`'s pointee).
//! Kani must not verify it: it fails at the loop, which it cannot check.
#![feature(stmt_expr_attributes, proc_macro_hygiene)]
use std::cell::Cell;

#[kani::proof]
fn ub_loop_contract_reserved_cell_slot_lost() {
    let mut a = [const { Cell::new(0u8) }; 8];
    let base: *mut Cell<u8> = (&raw mut a) as *mut Cell<u8>;
    let r: &mut [Cell<u8>; 2] = unsafe { &mut *(base as *mut [Cell<u8>; 2]) };
    let s: *mut Cell<u8> = unsafe { base.add(5) };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 1)]
    #[kani::loop_modifies(&i, &raw mut a)]
    while i < 1 {
        let p = r as *mut [Cell<u8>; 2] as *mut Cell<u8>;
        unsafe { *p.add(5) = Cell::new(1) };
        unsafe { *s = Cell::new(2) };
        i += 1;
    }
    let p = r as *mut [Cell<u8>; 2] as *mut u8;
    let _v = unsafe { *p.add(5) };
}
