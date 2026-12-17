// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_consume --cbmc-args --object-bits 12

//! The footprint has no `frees(b)`, so freeing memory that existed at the call fails as undecided.

#[kani::footprint(rd(b), wr(b))]
fn consume(b: Box<u8>) {
    drop(b)
}

#[kani::proof_for_contract(consume)]
fn check_consume() {
    consume(Box::new(kani::any()));
}
