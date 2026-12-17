// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Controls: right footprints with the clauses in both orders (`f`: the footprint above
//! `requires` and `ensures`; `g`: below them). Their proofs verify, and so does a harness without
//! stubs that calls both, directly and through a function pointer; with the stubs, the caller
//! fails only at the gate.

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
#[kani::requires(v <= 3)]
#[kani::ensures(|_| unsafe { *p } == v)]
unsafe fn f(p: *mut u8, v: u8) {
    unsafe { *p = v };
}

#[kani::requires(v <= 3)]
#[kani::ensures(|_| unsafe { *p } == v)]
#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn g(p: *mut u8, v: u8) {
    unsafe { *p = v };
}

#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let v: u8 = kani::any();
    kani::assume(v <= 3);
    unsafe { f(&raw mut a, v) };
}

#[kani::proof_for_contract(g)]
fn check_g() {
    let mut a: u8 = kani::any();
    let v: u8 = kani::any();
    kani::assume(v <= 3);
    unsafe { g(&raw mut a, v) };
}

fn plain_body() {
    let mut x = 0u8;
    unsafe { f(&raw mut x, 1) };
    let h: unsafe fn(*mut u8, u8) = std::hint::black_box(g);
    unsafe { h(&raw mut x, 2) };
    assert!(x == 2);
}

#[kani::proof]
fn plain() {
    plain_body()
}

#[kani::proof]
#[kani::stub_verified(f)]
#[kani::stub_verified(g)]
fn callers() {
    plain_body()
}
