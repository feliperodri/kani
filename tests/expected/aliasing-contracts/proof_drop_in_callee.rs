// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The allocation events of a proof, where no slot is filled, cover the locals that only drop glue
//! reaches: a callee's by-value argument that it drops, and a box the body allocates and drops.

struct Counter(u8);

impl Drop for Counter {
    fn drop(&mut self) {
        self.0 = 0;
    }
}

fn consume(_c: Counter) {}

#[kani::footprint()]
#[kani::requires(true)]
fn make_and_consume(v: u8) {
    consume(Counter(v));
    let b = Box::new(v);
    drop(b);
}

#[kani::proof_for_contract(make_and_consume)]
fn check_make_and_consume() {
    make_and_consume(kani::any());
}
