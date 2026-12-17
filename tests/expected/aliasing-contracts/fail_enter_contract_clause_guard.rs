// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_peek_bump --cbmc-args --object-bits 12

//! A body that brackets its undeclared write as a contract clause, which turns the checks off
//! there: the call of the bracket that the contract macros did not write fails as undecided, in
//! every mode.

#[kani::footprint(rd(p))]
#[kani::modifies(p)]
unsafe fn peek_bump(p: *mut u8) -> u8 {
    let v = unsafe { *p };
    let guard = kani::internal::enter_contract_clause_guard();
    unsafe { *p = v.wrapping_add(1) };
    drop(guard);
    v
}

#[kani::proof_for_contract(peek_bump)]
fn check_peek_bump() {
    let mut a: u8 = kani::any();
    let _ = unsafe { peek_bump(&raw mut a) };
}
