// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! `r` borrows byte 0 of a two-byte array, and the loop writes byte 1 through the raw parent:
//! Tree Borrows disables `r` at byte 1, which it never accesses, and `r` stays usable for its own
//! byte (Miri passes). The predicates describe a reference at its pointee's bytes only, so the
//! instance that tracks byte 1 does not decide `usable_wr(&r)`. (`r` is read in the loop, not
//! after it, which keeps the checks' generated `usable` clauses of loops out of the test.)

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn byte_range() {
    let n: u8 = kani::any();
    let mut a = [0u8; 2];
    let pa: *mut [u8; 2] = &raw mut a;
    let p = pa as *mut u8;
    let r = unsafe { &mut *p };
    *r = 1;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_wr(&r))]
    #[kani::loop_modifies(&i, pa)]
    while i < n {
        let _v = *r;
        unsafe { *p.add(1) = i };
        i += 1;
    }
}
