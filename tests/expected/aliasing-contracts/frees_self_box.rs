// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_consume --cbmc-args --object-bits 12

//! `frees(self)` for a `self: Box<Self>` receiver.

struct Node {
    v: u8,
}

impl Node {
    #[kani::footprint(frees(self))]
    fn consume(self: Box<Self>) {
        drop(self)
    }
}

#[kani::proof_for_contract(Node::consume)]
fn check_consume() {
    Box::new(Node { v: kani::any() }).consume();
}
