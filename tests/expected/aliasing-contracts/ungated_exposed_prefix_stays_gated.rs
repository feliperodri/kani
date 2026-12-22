// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! Exposures before the first stub, more than the exposure slots can follow: the caller exposes
//! three mutable references into `x`, then calls the stub with a pointer derived from a shared
//! reference, whose write in the body is undefined behavior at the call. A run whose slots cannot
//! follow an exposure stops only where another run follows it; every run that reaches the stub
//! has seen an exposure into the tracked allocation, outside the fragment that the stub soundness
//! proof covers, so the gate stays closed, and the stub's write fails through the shared
//! reference's tag. Never VERIFIED. Miri: the write through `p` is undefined behavior.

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
    let s: &u8 = &x;
    let p = s as *const u8 as *mut u8;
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
