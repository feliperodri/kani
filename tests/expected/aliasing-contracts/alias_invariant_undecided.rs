// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! An invariant `kani::alias::usable_wr(&r)` of a pointer created from an integer: no instance of
//! the checks decides it, so the loop fails as unsupported.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn invariant_undecided() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let p = &raw mut x;
    let r = std::ptr::with_exposed_provenance_mut::<u8>(p.expose_provenance());
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_wr(&r))]
    #[kani::loop_modifies(&i)]
    while i < n {
        i += 1;
    }
    let _ = &r;
}
