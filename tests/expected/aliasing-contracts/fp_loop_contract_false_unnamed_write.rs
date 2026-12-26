// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A false footprint next to a loop with a contract: the loop writes through `b`, which the
//! footprint does not name. The proof fails its footprint check (Miri: no undefined behavior; the
//! footprint omits the write). The proof uses MiniSat: with the default solver, its formula needs
//! more than 12 GiB, and the footprint check is left undecided.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(a))]
#[kani::modifies(b)]
pub fn put(a: &u8, b: &mut u8) -> u8 {
    let mut i = 0u8;
    #[kani::loop_invariant(i <= 1)]
    while i < 1 {
        *b = 1;
        i += 1;
    }
    *a
}

#[kani::proof_for_contract(put)]
#[kani::solver(minisat)]
fn check_put() {
    let x: u8 = kani::any();
    let mut y: u8 = kani::any();
    let _ = put(&x, &mut y);
}
