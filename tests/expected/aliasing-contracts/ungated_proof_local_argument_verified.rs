// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of the proofs with an argument into a global: the body names the global `G` but only
//! reads through its argument, and the proof passes the harness's own local, alone and tight; the
//! caller verifies. Miri: no undefined behavior.

static mut G: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(r)))]
fn f(r: &mut u8) -> u8 {
    let v = *r;
    if r as *mut u8 != &raw mut G { v } else { 0 }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let _ = f(&mut a);
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let _ = f(unsafe { &mut *px });
    let _v = *s;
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
