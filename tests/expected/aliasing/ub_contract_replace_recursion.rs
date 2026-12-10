// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts

//! The proof of a recursive function's contract checks one call of its body and replaces the
//! inner calls by the contract. Here the inner call reads through `q`, which freezes the outer
//! call's Active reborrow `a` of its local `y`, so the outer write through `a` is UB when
//! `n == 1`. The contract has no modifies clause, so the replaced inner call does nothing the
//! checks see: the proof must not verify.

#[kani::requires(n <= 1)]
#[kani::recursion]
unsafe fn rec(p: *const u8, n: u8) -> u8 {
    if n == 0 {
        unsafe { *p }
    } else {
        let mut y = 0u8;
        let q = &mut y as *mut u8;
        let a = unsafe { &mut *q };
        *a = 1;
        let v = unsafe { rec(q, n - 1) };
        *a = 2;
        v
    }
}

#[allow(dead_code)]
fn caller() {
    let x = 0u8;
    unsafe { rec(&x as *const u8, 1) };
}

#[kani::proof_for_contract(rec)]
fn ub_contract_replace_recursion() {
    let x: u8 = kani::any();
    let n: u8 = kani::any();
    unsafe { rec(&x as *const u8, n) };
}
