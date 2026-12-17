// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! Nested loops whose invariants both use a predicate of `kani::alias`, and hold: each loop
//! checks and assumes its own clauses.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn invariant_nested() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let q = &raw mut x;
    let r = unsafe { &mut *q };
    *r = 1;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_wr(&r))]
    #[kani::loop_modifies(&i)]
    while i < n {
        let mut j: u8 = 0;
        #[kani::loop_invariant(j <= n && kani::alias::usable_rd(&r))]
        #[kani::loop_modifies(&j)]
        while j < n {
            let _v = *r;
            j += 1;
        }
        i += 1;
    }
    *r = 2;
}
