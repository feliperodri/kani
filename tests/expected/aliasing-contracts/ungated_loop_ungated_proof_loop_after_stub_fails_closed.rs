// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the head of a loop that carries a pointer fails as undecided after a
//! footprint stub also inside the proof of a footprint: the loop theorems carry the proof's checks
//! through the head only before any stub (the head's abstraction after a stub is not a program's
//! run, which the stub soundness proof is about).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(wr(r))]
#[kani::modifies(r)]
fn set(r: &mut u8) {
    *r = 1;
}

#[kani::proof_for_contract(set)]
fn check_set() {
    let mut a: u8 = kani::any();
    set(&mut a);
}

#[kani::footprint(rd(v))]
fn last_after_set(v: &[u8; 3]) -> u8 {
    let mut x = 0u8;
    set(&mut x);
    let mut r: &u8 = &v[0];
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 3)]
    while i < 3 {
        r = &v[i];
        i += 1;
    }
    *r ^ x
}

#[kani::proof_for_contract(last_after_set)]
#[kani::stub_verified(set)]
fn check_last_after_set() {
    let b: [u8; 3] = kani::any();
    let _ = last_after_set(&b);
}
