// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A raw pointer carried through a buffer, and the reference it was derived from, which the
//! loop does not assign, written after the loop: the head keeps the relation between them. Kani
//! cannot check this loop yet: in an execution that follows the owner reference in an exposure
//! slot, the head relates the carried pointer only to the watched and protected slots, so an
//! iteration's write can change the owner, and the checks fail closed at the end of the iteration.
//! Miri: no undefined behavior.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn pointer_and_owner() {
    let mut buf = [0u8; 4];
    let bp = &raw mut buf;
    let s: &mut [u8; 4] = unsafe { &mut *bp };
    let base = s.as_mut_ptr();
    let mut p = base;
    let mut i = 0usize;
    #[kani::loop_invariant(i <= 4 && p == base.wrapping_add(i))]
    #[kani::loop_modifies(&i, &p, bp)]
    while i < 4 {
        unsafe {
            *p = 1;
            p = p.add(1);
        }
        i += 1;
    }
    s[0] = 2;
    let _v = s[3];
}
