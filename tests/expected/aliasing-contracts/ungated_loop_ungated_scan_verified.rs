// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the stub of a footprint whose body reads a slice in a loop with a contract
//! passes its gate: the loop theorems carry the proof's checks through the loop's abstraction to
//! the real body. The proof verifies, and so does the caller, which reads through a shared
//! reference after the call (Miri: no undefined behavior).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(s))]
fn sum(s: &[u8]) -> u8 {
    let mut acc: u8 = 0;
    let mut i: usize = 0;
    let len = s.len();
    #[kani::loop_invariant(i <= len)]
    while i < len {
        acc = acc.wrapping_add(s[i]);
        i += 1;
    }
    acc
}

#[kani::proof_for_contract(sum)]
#[kani::pointer_harness(2)]
fn check_sum() {
    let b: [u8; 2] = kani::any();
    let _ = sum(&b);
}

#[kani::proof]
#[kani::stub_verified(sum)]
fn caller() {
    let a = [1u8, 2u8];
    let r = &a;
    let _v = sum(&a);
    let _w = r[0];
}
