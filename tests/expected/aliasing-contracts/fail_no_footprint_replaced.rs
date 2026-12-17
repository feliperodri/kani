// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness use_plain --cbmc-args --object-bits 12

//! No footprint describes the replaced function's accesses: it fails closed, as without footprints.

#[kani::requires(true)]
unsafe fn peek_plain(p: *const u8) -> u8 {
    unsafe { *p }
}

#[kani::proof_for_contract(peek_plain)]
fn check_peek_plain() {
    let x: u8 = kani::any();
    unsafe { peek_plain(&x as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(peek_plain)]
fn use_plain() {
    let x = 1u8;
    let _ = unsafe { peek_plain(&x as *const u8) };
}
