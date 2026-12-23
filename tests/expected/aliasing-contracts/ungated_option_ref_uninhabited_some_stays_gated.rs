// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The caller passes `Some(&Void)`, a reference to an uninhabited type made from a pointer into an
//! array, which is no value (Miri: UB, "a reference pointing to uninhabited type"). The proof
//! covers `None` only, and on `Some` the body writes through `q`, outside its footprint: the stub
//! stays gated, and the harness that runs the body reports the write's undefined behavior.

pub enum Void {}

#[cfg_attr(kani, kani::footprint(rd(q)))]
unsafe fn g(x: Option<&Void>, q: *mut u8) -> u8 {
    if x.is_some() {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(16)]
fn check_g() {
    let mut b: u8 = kani::any();
    let _ = unsafe { g(None, &raw mut b) };
}

fn caller_body() {
    let a = [0u8; 4];
    let p = &raw const a as *const Void;
    let x: Option<&Void> = Some(unsafe { &*p });
    let mut y: u8 = 0;
    let py = &raw mut y;
    let s = unsafe { &*py };
    let _ = unsafe { g(x, py) };
    let _w = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(g)]
fn caller() {
    caller_body()
}

#[cfg(kani)]
#[kani::proof]
fn caller_plain() {
    caller_body()
}

fn main() {
    caller_body()
}
