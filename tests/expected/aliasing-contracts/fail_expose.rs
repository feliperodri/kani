// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A proved body that exposes a pointer fails closed: footprints do not describe exposures.

#[kani::footprint()]
#[kani::requires(true)]
fn leak(p: *mut u8) -> usize {
    p.expose_provenance()
}

#[kani::proof_for_contract(leak)]
fn check_leak() {
    let mut a: u8 = kani::any();
    leak(&raw mut a);
}
