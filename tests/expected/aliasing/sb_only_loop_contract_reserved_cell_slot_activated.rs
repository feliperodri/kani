// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! `ub_loop_contract_reserved_cell_slot_lost_after_loop` without the foreign write: an iteration of
//! a loop with a contract writes `a[5]` through `p0`, a raw pointer with the tag of `r`, a
//! `&mut [Cell<u8>; 2]`, outside `r`'s pointee, and `r` is read there after the loop. Stacked
//! Borrows reports the write outside `r`'s pointee; Tree Borrows accepts the program, and Kani
//! verifies it: the roots of the loop's writes let the write activate `r`'s permission at `a[5]`,
//! and no write disables it.
#![feature(stmt_expr_attributes, proc_macro_hygiene)]
use std::cell::Cell;

#[kani::proof]
fn sb_only_loop_contract_reserved_cell_slot_activated() {
    let mut a = [const { Cell::new(0u8) }; 8];
    let base: *mut Cell<u8> = (&raw mut a) as *mut Cell<u8>;
    let r: &mut [Cell<u8>; 2] = unsafe { &mut *(base as *mut [Cell<u8>; 2]) };
    let s: *mut Cell<u8> = unsafe { base.add(5) };
    let p0 = r as *mut [Cell<u8>; 2] as *mut Cell<u8>;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 1)]
    #[kani::loop_modifies(&i, &raw mut a)]
    while i < 1 {
        unsafe { *p0.add(5) = Cell::new(1) };
        let _ = s;
        i += 1;
    }
    let p = r as *mut [Cell<u8>; 2] as *mut u8;
    let _v = unsafe { *p.add(5) };
}
