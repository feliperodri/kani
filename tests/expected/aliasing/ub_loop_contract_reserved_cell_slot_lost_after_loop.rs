// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! An iteration of a loop with a contract activates, then disables, the permission of a mutable
//! reference with interior mutability at a byte outside its pointee: `r`, a `&mut [Cell<u8>; 2]`,
//! at `a[5]`. The activating write goes through `p0`, a raw pointer with `r`'s tag made before the
//! loop and used with an offset, whose root counts at every byte, so the roots of the loop's writes
//! let it activate `r`'s permission there, and the head may disable that permission. The foreign
//! write goes through `s`, a raw pointer with the allocation's root tag. `r` is read at `a[5]`
//! after the loop: Miri reports undefined behavior there (Stacked Borrows at the first write
//! outside `r`'s pointee), and so does Kani.
#![feature(stmt_expr_attributes, proc_macro_hygiene)]
use std::cell::Cell;

#[kani::proof]
fn ub_loop_contract_reserved_cell_slot_lost_after_loop() {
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
        unsafe { *s = Cell::new(2) };
        i += 1;
    }
    let p = r as *mut [Cell<u8>; 2] as *mut u8;
    let _v = unsafe { *p.add(5) };
}
