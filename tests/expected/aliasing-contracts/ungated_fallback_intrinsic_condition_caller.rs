// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options -Z aliasing-footprints-ungated --cbmc-args --object-bits 12

//! In the ungated mode, a stub whose condition passes a closure that assumes to an intrinsic whose
//! fallback body Kani runs (`contract_check_requires`): in the caller, the assumption would keep
//! only the executions where `c` is 0, and miss the caller's undefined behavior where it is not
//! (Miri: UB in `main`). The gate's walk of the stub's clauses follows the fallback body, so the
//! stub stays gated, and the proof fails as unsupported.

#![feature(core_intrinsics, contracts_internals)]
#![allow(unused, internal_features, incomplete_features)]

#[cfg_attr(kani, kani::footprint(if { let v: u8 = unsafe { *r }; core::intrinsics::contract_check_requires(|| { kani::assume(v == 0); true }); true } { rd(r), wr(q) } else { rd(r), wr(q) }))]
#[cfg_attr(kani, kani::modifies(q))]
unsafe fn f(r: *const u8, q: *mut u8) {
    unsafe { *q = 1 };
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(2)]
fn check_f() {
    let a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { f(&raw const a, &raw mut b) };
}

fn caller_body(c: u8) {
    let mut b = 0u8;
    unsafe { f(&raw const c, &raw mut b) };
    let mut d = 0u8;
    let pd = &raw mut d;
    if c != 0 {
        let x = unsafe { &mut *pd };
        unsafe { *pd = 1 };
        *x = 2;
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body(kani::any())
}

fn main() {
    caller_body(5)
}
