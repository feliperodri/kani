// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
// compile-flags: --edition 2021

//! As `ok_alias_field_capture_2021`, with the field's reference invalidated before the loop by a
//! write through its raw parent: the clause `usable_wr(&s.r)` fails where the loop starts, and
//! the write through `s.r` after the loop is undefined behavior (Miri: UB there).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

struct S<'a> {
    k: u8,
    r: &'a mut u8,
}

#[kani::proof]
fn field_capture_invalidated() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let p = &raw mut x;
    let s = S { k: 1, r: unsafe { &mut *p } };
    *s.r = 1;
    unsafe { *p = 2 };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && s.k == 1 && kani::alias::usable_wr(&s.r))]
    #[kani::loop_modifies(&i)]
    while i < n {
        i += 1;
    }
    *s.r = 3;
}
