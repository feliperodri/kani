// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! The same loop; a new reborrow of the owner writes after the loop, then the carried pointer
//! does: undefined behavior.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn pointer_and_owner_stale() {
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
    let t: &mut [u8; 4] = &mut *s;
    t[0] = 2;
    unsafe { *p.sub(4) = 3 };
    t[1] = 4;
}
