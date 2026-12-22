// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A precondition's helper runs a loop with a contract that does not exit where the value is 2.
//! Kani's loop contracts assume that the loop exits, so the stub's evaluation of the precondition
//! would cut every execution of the caller in which the value is 2, which the real program, which
//! never runs the clause, goes on with. The clause walk counts a loop with a contract as an effect
//! (GATED). Miri: the read through `s` after the write is undefined behavior.
#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[cfg(kani)]
fn allowed(p: *const u8) -> bool {
    let v = unsafe { *p };
    #[kani::loop_invariant(true)]
    while v == 2 {}
    true
}

#[cfg_attr(kani, kani::requires(allowed(p)))]
#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn peek(p: *const u8) -> u8 {
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(peek)]
#[kani::pointer_harness(1)]
fn check_peek() {
    let a: u8 = kani::any();
    let _ = unsafe { peek(&raw const a) };
}

fn caller_body(v: u8) {
    let mut x = v;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _v = unsafe { peek(px) };
    if x == 2 {
        unsafe { *px = 3 };
        let _w = *s;
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(peek)]
fn caller() {
    caller_body(kani::any())
}

fn main() {
    caller_body(2)
}
