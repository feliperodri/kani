// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness after_call --cbmc-args --object-bits 12

//! The stub's value havoc builds a new box, so the postcondition (the same allocation) holds for
//! none of its values: every execution stops in the stub, and the false assertion after the call
//! would hold vacuously. The run fails instead of GATED.

#[kani::footprint(rd(b))]
#[kani::ensures(|r: &Box<u16>| (&**r as *const u16) == old(&*b as *const u16))]
fn same_allocation(b: Box<u16>) -> Box<u16> {
    let _v = *b;
    b
}

#[kani::proof_for_contract(same_allocation)]
fn check_same_allocation() {
    let b = Box::new(kani::any::<u16>());
    let _ = same_allocation(b);
}

#[kani::proof]
#[kani::stub_verified(same_allocation)]
fn after_call() {
    let b = Box::new(3u16);
    let b2 = same_allocation(b);
    assert!(*b2 == 4);
}
