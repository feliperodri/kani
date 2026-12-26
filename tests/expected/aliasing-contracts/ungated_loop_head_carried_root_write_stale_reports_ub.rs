// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A loop that carries a raw pointer with the allocation's root tag and writes through it; a
//! shared reference made before the loop is read after it, which the loop's writes disabled, and
//! Kani reports the read (Miri: undefined behavior at the read). A carried roots' clause assumed
//! false at the first head would prune the run and hide the read.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn carried_root_write_stale() {
    let mut a = [0u8; 2];
    let p = &raw mut a as *mut u8;
    let s = unsafe { &*p };
    let mut q = p;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2 && q == p.wrapping_add(i as usize))]
    #[kani::loop_modifies(&i, &q, &raw mut a)]
    while i < 2 {
        unsafe { *q = 1 };
        q = q.wrapping_add(1);
        i += 1;
    }
    let _v = *s;
}
