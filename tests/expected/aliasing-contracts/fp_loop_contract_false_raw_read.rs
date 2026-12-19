// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A false footprint next to a loop with a contract: the loop reads through the raw pointer `b`,
//! which the footprint does not name (a raw pointer argument has no entry retag that would cover
//! the read). The proof fails its footprint check (Miri: no undefined behavior; the footprint
//! omits the read).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(a))]
pub unsafe fn raw_both(a: *const u8, b: *const u8) -> u8 {
    let mut acc = 0u8;
    let mut i = 0u8;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        acc ^= unsafe { *a ^ *b };
        i += 1;
    }
    acc
}

#[kani::proof_for_contract(raw_both)]
fn check_raw_both() {
    let x: u8 = kani::any();
    let y: u8 = kani::any();
    let _ = unsafe { raw_both(&raw const x, &raw const y) };
}
