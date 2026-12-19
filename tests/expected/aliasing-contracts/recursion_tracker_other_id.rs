// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Misuse of Kani's internal state: the harness makes the contract check of another instance id
//! in progress before its own call of the function under verification, which then gets the mode
//! of another instance, not the check's. The proof would not run there: the call fails closed.

#[kani::footprint(rd(r))]
#[kani::modifies(r)]
fn bad(r: &mut u8) {
    *r = 4;
}

#[kani::proof_for_contract(bad)]
fn check_claim_other_id() {
    let _ = kani::internal::contract_check_mode(99, 3, 4, true);
    let mut x: u8 = kani::any();
    bad(&mut x);
}
