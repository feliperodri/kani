// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the head of a loop that carries a reference runs inside the proof of a
//! footprint, and a `kani::alias` predicate in its invariant that the checks cannot decide (the
//! tag of the pointer it names is unknown) fails as undecided where it is checked, never assumed:
//! the proof does not verify, and the caller that relies on its stub stays GATED.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(v))]
fn last(v: &[u8; 3]) -> u8 {
    let mut r: &u8 = &v[0];
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 3 && kani::alias::usable_rd(&r))]
    while i < 3 {
        r = &v[i];
        i += 1;
    }
    *r
}

#[kani::proof_for_contract(last)]
#[kani::pointer_harness(3)]
fn check_last() {
    let b: [u8; 3] = kani::any();
    let _ = last(&b);
}

#[kani::proof]
#[kani::stub_verified(last)]
fn caller() {
    let a = [1u8, 2u8, 3u8];
    let _v = last(&a);
}
