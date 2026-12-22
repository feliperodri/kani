// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer made by transmuting an integer is outside the fragment that the stub soundness proof
//! covers, as one made from an integer by a cast: passed to the stub, its tag is unknown, so the
//! placement is not one a proof covered, and the stub's access through it is undecided (it fails
//! closed). Miri: the transmuted pointer has no provenance, and reading through it is undefined
//! behavior.

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn f(p: *const u8) -> u8 {
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let a: u8 = kani::any();
    let _ = unsafe { f(&raw const a) };
}

fn caller_body() {
    let x: u8 = 3;
    let addr = (&raw const x).expose_provenance();
    let p: *const u8 = unsafe { core::mem::transmute::<usize, *const u8>(addr) };
    let _ = unsafe { f(p) };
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
