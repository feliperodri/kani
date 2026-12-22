// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options -Z loop-contracts --cbmc-args --object-bits 12

//! The control of the loops with a contract before a stub: the same caller with its loop after the
//! stub's call and no pointer stored before it; the gate passes before the loop's head, and the
//! caller verifies. Miri: no undefined behavior.

#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

#[cfg_attr(kani, kani::footprint(rd(pp), rd(q)))]
unsafe fn f(pp: *const usize, q: *mut u8) -> u8 {
    let loaded = unsafe { *(pp as *const *mut u8) };
    if loaded == q {
        unsafe { *loaded = 9 };
    }
    unsafe { *q }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(4)]
fn check_f() {
    let b: u8 = kani::any();
    let cell: *const u8 = &raw const b;
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw const cell as *const usize, &raw mut a) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let slot: usize = 0;
    let _ = unsafe { f(&raw const slot, px) };
    let _v = *s;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 2))]
    #[cfg_attr(kani, kani::loop_modifies(&i))]
    while i < 2 {
        i += 1;
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
