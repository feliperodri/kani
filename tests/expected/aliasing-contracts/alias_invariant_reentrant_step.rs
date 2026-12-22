// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! As `alias_invariant_reentrant_entry`, where the outer clause fails where an iteration ends:
//! each iteration reads through `r` and then writes through the root (Miri: UB at the read in the
//! second iteration). The function fails closed where it starts.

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
fn reentrant_step() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let q = &raw mut x;
    let r = unsafe { &mut *q };
    *r = 1;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_wr(&r) && helper())]
    #[kani::loop_modifies(&i, q)]
    while i < n {
        let _v = *r;
        unsafe { *q = 5 };
        i += 1;
    }
}
