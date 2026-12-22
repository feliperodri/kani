// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! An invariant that calls a function with a loop of its own whose invariant uses `kani::alias`:
//! the inner loop's evaluation would begin while the outer one runs and replace its flags, which
//! lost the outer clause `usable_wr(&r)`, false where the loop starts, and hid the undefined
//! behavior at `*r = 3` (Miri: UB there). The function fails closed where it starts instead: the
//! invariant runs a loop with a contract, an effect of its evaluation.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

// A loop whose invariant uses a predicate that no instance decides (`g` is null), so the helper's
// own clauses never fail. The `__VERIFIER_` name keeps CBMC's contract instrumentation away from
// it, which keeps the test small: its loop is unwound.
#[unsafe(export_name = "__VERIFIER_alias_nested_helper")]
fn helper() -> bool {
    let g: *const u8 = core::ptr::null();
    let mut j: u8 = 0;
    #[kani::loop_invariant(j <= 1 && kani::alias::known(&g))]
    #[kani::loop_modifies(&j)]
    while j < 1 {
        j += 1;
    }
    true
}

#[kani::proof]
fn reentrant_entry() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let p = &raw mut x;
    let r = unsafe { &mut *p };
    *r = 1;
    unsafe { *p = 2 };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_wr(&r) && helper())]
    #[kani::loop_modifies(&i)]
    while i < n {
        i += 1;
    }
    *r = 3;
}
