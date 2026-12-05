// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z stubbing

//! As `ub_contract_replace_raw_read`, but the caller does not use `a` after the call, so the
//! program has no UB. The checks cannot tell this program from that one without knowing what
//! `peek` does, which its contract does not say: the call is unsupported.

#[kani::requires(true)]
#[kani::ensures(|_: &u8| true)]
unsafe fn peek(p: *const u8) -> u8 {
    unsafe { *p }
}

fn caller() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let a = unsafe { &mut *p };
    *a = 1;
    let _v = unsafe { peek(p) };
}

#[kani::proof_for_contract(peek)]
fn check_peek() {
    let x: u8 = kani::any();
    unsafe { peek(&x as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(peek)]
fn ok_contract_replace_unsupported() {
    caller();
}
