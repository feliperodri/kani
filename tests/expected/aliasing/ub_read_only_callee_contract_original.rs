// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts --no-assert-contracts
//! A read-only function with a contract, in a harness that runs every contract's original body:
//! the check follows only the original body of the contract's code, so the function gets no entry
//! tag, and its entry read through an invalidated reference is undefined behavior.

#[kani::requires(true)]
#[inline(never)]
fn first(s: &[u8; 2]) -> u8 {
    s[0]
}

#[kani::proof]
fn ub_read_only_callee_contract_original() {
    let mut a = [1u8, 2];
    let p = &raw mut a;
    let r = unsafe { &mut *p };
    unsafe { (*p)[1] = 3 };
    let _ = first(r);
}
