// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of `ungated_exposed_prefix_stays_gated`: the same exposures before the first stub,
//! then a call with a pointer from a mutable reference, which the body may write through. The
//! call has no undefined behavior, but an exposure into the tracked allocation before the first
//! stub is outside the fragment that the stub soundness proof covers: the gate stays closed
//! (GATED). Miri: no undefined behavior.

#[cfg_attr(kani, kani::footprint(wr(p)))]
#[cfg_attr(kani, kani::modifies(p))]
unsafe fn f(p: *mut u8) {
    unsafe { *p = 9 };
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    unsafe { f(&raw mut a) };
}

fn caller_body() {
    let mut x = 0u8;
    let r1: &mut u8 = &mut x;
    let _e1 = (r1 as *mut u8).expose_provenance();
    let r2: &mut u8 = &mut x;
    let _e2 = (r2 as *mut u8).expose_provenance();
    let r3: &mut u8 = &mut x;
    let _e3 = (r3 as *mut u8).expose_provenance();
    let p: *mut u8 = &mut x;
    unsafe { f(p) };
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
