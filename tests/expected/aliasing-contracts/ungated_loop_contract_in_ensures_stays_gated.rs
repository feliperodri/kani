// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! The same loop in a postcondition's helper: the stub's assumption of the postcondition would cut
//! every execution of the caller in which the result is 2 (and the proof's check of the
//! postcondition is cut there too). The clause walk counts a loop with a contract as an effect
//! (GATED). Miri: the read through `s` after the write is undefined behavior.
#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[cfg(kani)]
fn spin_if_two(r: u8) -> bool {
    #[kani::loop_invariant(true)]
    while r == 2 {}
    true
}

#[cfg_attr(kani, kani::ensures(|r: &u8| *r == unsafe { *p } && spin_if_two(*r)))]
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
