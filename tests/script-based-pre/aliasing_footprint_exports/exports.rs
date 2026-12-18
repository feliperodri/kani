// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Harnesses that fail by a rule on the footprint covers, which no failed property records:
//! `clause_only` checks no footprint (its only call of `peek` is inside a precondition, which runs
//! the original body), and the stub of `same_allocation` in `after_call` returns no value (its
//! postcondition, the same allocation, holds for none of the boxes its value havoc builds).
//! `check_get` proves a true footprint.

#[kani::footprint(rd(a))]
unsafe fn peek(a: *const u8, b: *const u8) -> u8 {
    unsafe { *a ^ *b }
}

#[kani::requires(unsafe { peek(a, b) } == unsafe { *a ^ *b })]
unsafe fn user(a: *const u8, b: *const u8) -> u8 {
    0
}

#[kani::footprint(rd(a))]
unsafe fn get(a: *const u8) -> u8 {
    unsafe { *a }
}

#[kani::footprint(rd(b))]
#[kani::ensures(|r: &Box<u16>| (&**r as *const u16) == old(&*b as *const u16))]
fn same_allocation(b: Box<u16>) -> Box<u16> {
    let _v = *b;
    b
}

#[kani::proof_for_contract(peek)]
fn clause_only() {
    let x: u8 = kani::any();
    let y: u8 = kani::any();
    let _ = unsafe { user(&raw const x, &raw const y) };
}

#[kani::proof_for_contract(get)]
fn check_get() {
    let x: u8 = kani::any();
    let _ = unsafe { get(&raw const x) };
}

#[kani::proof_for_contract(same_allocation)]
fn check_same_allocation() {
    let b = Box::new(kani::any::<u16>());
    let _ = same_allocation(b);
}

#[kani::proof]
#[kani::stub_verified(same_allocation)]
fn after_call() {
    let b = Box::new(3u16);
    let b2 = same_allocation(b);
    assert!(*b2 == 3);
}
