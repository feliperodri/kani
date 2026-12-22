// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control: clauses that do not assume, with a postcondition (assumed by the stub, the one
//! assumption its clauses may reach): the caller verifies.

#[kani::requires(k < 4)]
#[kani::ensures(|r: &u8| *r == unsafe { *p })]
#[kani::footprint(rd(p))]
unsafe fn peek_checked(p: *const u8, k: u8) -> u8 {
    let _ = k;
    unsafe { *p }
}

#[kani::proof_for_contract(peek_checked)]
#[kani::pointer_harness(1)]
fn check_peek_checked() {
    let a: u8 = kani::any();
    unsafe { peek_checked(&a, kani::any()) };
}

#[kani::proof]
#[kani::stub_verified(peek_checked)]
fn caller() {
    let x = 3u8;
    let v = unsafe { peek_checked(&x, 1) };
    assert!(v == 3);
}
