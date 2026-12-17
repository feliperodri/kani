// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! Nested loops whose invariants use `kani::alias::usable_wr(&r)` (outer) and `usable_rd(&r)`
//! (inner), where the inner loop writes through the root after reading through `r`: the inner
//! loop's clause fails where an iteration ends (the next read through `r` is undefined
//! behavior).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn invariant_nested_write() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let q = &raw mut x;
    let r = unsafe { &mut *q };
    *r = 1;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_wr(&r))]
    #[kani::loop_modifies(&i, q)]
    while i < n {
        let mut j: u8 = 0;
        #[kani::loop_invariant(j <= n && kani::alias::usable_rd(&r))]
        #[kani::loop_modifies(&j, q)]
        while j < n {
            let _v = *r;
            unsafe { *q = 5 };
            j += 1;
        }
        i += 1;
    }
    *r = 2;
}
