// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_consume --cbmc-args --object-bits 12

//! The function deallocates its `Box` argument: `frees(b)`, which also lets the proof's write-set
//! check accept the deallocation.

#[kani::footprint(frees(b))]
fn consume(b: Box<u8>) {
    drop(b)
}

#[kani::proof_for_contract(consume)]
fn check_consume() {
    consume(Box::new(kani::any()));
}
