// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The body assigns its argument in a loop with a contract, so the contract's modifies wrapper
//! captures it through a mutable reference: the loop's roots do not read through such a capture,
//! and the proof fails closed (Miri: no undefined behavior; the footprint names both reads).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(a), rd(b))]
pub fn pick<'a>(mut a: &'a u8, b: &'a u8) -> u8 {
    let mut acc = 0u8;
    let mut i = 0u8;
    #[kani::loop_invariant(i <= 1)]
    while i < 1 {
        acc ^= *a;
        a = b;
        i += 1;
    }
    acc
}

#[kani::proof_for_contract(pick)]
fn check_pick() {
    let x: u8 = kani::any();
    let y: u8 = kani::any();
    let _ = pick(&x, &y);
}
