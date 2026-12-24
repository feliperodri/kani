// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The functions that open and close the evaluation of a contract clause are public, for the
//! brackets that the loop contract macros write, but a call of them turns no specification mode on:
//! the write that the body brackets with them is checked, and the proof fails on the footprint,
//! which reads only.

#[kani::footprint(rd(p))]
#[kani::modifies(p)]
unsafe fn peek_bump(p: *mut u8) -> u8 {
    let v = unsafe { *p };
    kani::internal::enter_contract_clause();
    unsafe { *p = v.wrapping_add(1) };
    kani::internal::exit_contract_clause();
    v
}

#[kani::proof_for_contract(peek_bump)]
fn check_peek_bump() {
    let mut a: u8 = kani::any();
    let _ = unsafe { peek_bump(&raw mut a) };
}
