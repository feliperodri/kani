// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
// compile-flags: --edition 2021

//! In edition 2021 a loop invariant's closure captures the field place it uses: `usable_wr(&s.r)`
//! captures `&s.r`, not `&s`. The checks store the field's tag where the predicate reads it, as
//! for a captured variable, and the invariant holds (Miri passes).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

struct S<'a> {
    k: u8,
    r: &'a mut u8,
}

#[kani::proof]
fn field_capture() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let s = S { k: 0, r: &mut x };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && s.k == 0 && kani::alias::usable_wr(&s.r))]
    #[kani::loop_modifies(&i)]
    while i < n {
        i += 1;
    }
    *s.r = 2;
}
