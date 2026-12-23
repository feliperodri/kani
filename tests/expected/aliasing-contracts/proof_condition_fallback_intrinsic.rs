// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint condition that passes a closure to an intrinsic whose fallback body Kani runs
//! (`contract_check_requires`, which calls it): the closure's `kani::assume` would drop the
//! executions where `*p` is not 0 before the body. The walk of the clauses follows the fallback
//! body, and the proof fails as unsupported (Miri: UB in `main`).

#![feature(core_intrinsics, contracts_internals)]
#![allow(unused, internal_features, incomplete_features, arithmetic_overflow)]

#[cfg_attr(kani, kani::footprint(if { let v: u8 = unsafe { *p }; core::intrinsics::contract_check_requires(|| { kani::assume(v == 0); true }); true } { wr(p), wr(q) } else { wr(p), wr(q) }))]
#[cfg_attr(kani, kani::modifies(q))]
unsafe fn f(p: *mut u8, q: *mut u8) {
    if unsafe { *p } != 0 {
        let x = unsafe { &mut *q };
        unsafe { *q = 1 };
        *x = 2;
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { f(&raw mut a, &raw mut b) };
}

fn main() {
    let mut a = 5u8;
    let mut b = 0u8;
    unsafe { f(&raw mut a, &raw mut b) };
}
