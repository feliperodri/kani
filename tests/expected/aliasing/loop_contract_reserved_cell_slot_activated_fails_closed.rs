// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! `watched-only/ub_loop_contract_reserved_cell_slot_lost` without the foreign write: an iteration
//! of a loop with a contract writes `a[5]` through a raw pointer derived from `r`, a
//! `&mut [Cell<u8>; 2]`, outside `r`'s pointee, and `r` is read there after the loop. Miri with Tree
//! Borrows reports no undefined behavior; Stacked Borrows reports the write outside `r`'s pointee.
//! The write activates `r`'s Reserved permission at `a[5]`, which the head kept as it was where the
//! loop started and which no root of the loop's writes may activate (a reference's root counts
//! only at its pointee's bytes), so the check where the iteration ends fails closed.
#![feature(stmt_expr_attributes, proc_macro_hygiene)]
use std::cell::Cell;

#[kani::proof]
fn loop_contract_reserved_cell_slot_activated_fails_closed() {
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
        let _ = s;
        i += 1;
    }
    let p = r as *mut [Cell<u8>; 2] as *mut u8;
    let _v = unsafe { *p.add(5) };
}
