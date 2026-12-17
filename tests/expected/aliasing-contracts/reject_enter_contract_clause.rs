// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The markers of a contract clause's specification mode are no longer public: code that calls them
//! does not compile.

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
