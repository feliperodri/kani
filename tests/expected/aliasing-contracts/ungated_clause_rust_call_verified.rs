// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of the clauses that call C functions: a precondition that calls a Rust function with
//! a body, which neither assumes nor writes, has no effect, and the caller verifies. Miri: no
//! undefined behavior.

#[inline(never)]
fn same(p: *mut u8) -> *mut u8 {
    p
}

#[cfg_attr(kani, kani::footprint(rd(p)))]
#[cfg_attr(kani, kani::requires(same(p) == p))]
unsafe fn f(p: *mut u8) -> u8 {
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw mut a) };
}

fn caller_body(v: u8) {
    let mut x = v;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let _ = unsafe { f(px) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body(kani::any())
}

fn main() {
    caller_body(1)
}
