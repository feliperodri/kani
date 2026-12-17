// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint stub inside the proof of another footprint runs from that proof's havoc, and the
//! proof's end check relies on it: GATED. The stub soundness proof, which lifting the gate in a
//! later version relies on, does not cover such a stub, so its gate would stay there too.

#[kani::footprint(wr(r))]
#[kani::modifies(r)]
fn inner(r: &mut u8) {
    *r = 1;
}

#[kani::proof_for_contract(inner)]
fn check_inner() {
    let mut a: u8 = kani::any();
    inner(&mut a);
}

#[kani::footprint(wr(r))]
#[kani::modifies(r)]
fn outer(r: &mut u8) {
    inner(r);
}

#[kani::proof_for_contract(outer)]
#[kani::stub_verified(inner)]
fn check_outer() {
    let mut a: u8 = kani::any();
    outer(&mut a);
}
