// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A loop that carries a raw pointer with the allocation's root tag and writes through it; the
//! array is read through the raw pointer after the loop, and the harness verifies (Miri: no
//! undefined behavior). The carried root is not exact, so its writes may activate every slot, in
//! the roots and in the carried roots' clause alike.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn carried_root_write_ok() {
    let mut a = [0u8; 2];
    let p = &raw mut a as *mut u8;
    let mut q = p;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2 && q == p.wrapping_add(i as usize))]
    #[kani::loop_modifies(&i, &q, &raw mut a)]
    while i < 2 {
        unsafe { *q = 1 };
        q = q.wrapping_add(1);
        i += 1;
    }
    let _v = unsafe { *p };
}
