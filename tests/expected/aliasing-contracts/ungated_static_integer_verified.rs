// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A static source out of the gate: `rd(static N)` of an integer type, read by the body, whose
//! proof's top-level call gives `N` every byte pattern (the generated pointer harness places
//! `p`). The caller's stub passes its gate, and the caller verifies. Miri: no undefined behavior.

static mut N: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(static N), rd(p)))]
unsafe fn f(p: *mut u8) -> u8 {
    unsafe { (*p).wrapping_add(N) }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw mut a) };
}

fn caller_body(v: u8) {
    unsafe { N = 3 };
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
