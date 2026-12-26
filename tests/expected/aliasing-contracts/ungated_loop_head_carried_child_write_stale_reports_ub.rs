// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A loop that carries a raw pointer with the tag of a mutable reference and writes through it; a
//! shared reference made from it before the loop, a child of that tag, is read after the loop,
//! which the loop's writes disabled, and Kani reports the read (Miri: undefined behavior at the
//! read). If the roots let the carried root's writes activate fewer slots than the carried roots'
//! clause, which holds the child, the first head would assume the clause false and prune the run.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn carried_ref_write_child_stale() {
    let mut a = [0u8; 2];
    let t = &mut a;
    let tp = t as *mut [u8; 2] as *mut u8;
    let w = unsafe { &*tp };
    let mut q = tp;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2 && q == tp.wrapping_add(i as usize))]
    #[kani::loop_modifies(&i, &q, tp as *mut [u8; 2])]
    while i < 2 {
        unsafe { *q = 1 };
        q = q.wrapping_add(1);
        i += 1;
    }
    let _v = *w;
}
