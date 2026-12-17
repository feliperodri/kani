// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! The stub drops the receiver of `frees(self)` (it forgets other by-value receivers): the caller's
//! write through the raw pointer is a use after free.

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

#[kani::proof]
#[kani::stub_verified(Node::consume)]
fn caller() {
    let raw = Box::into_raw(Box::new(Node { v: 0 }));
    unsafe { Box::from_raw(raw) }.consume();
    unsafe { (*raw).v = 1 };
}
