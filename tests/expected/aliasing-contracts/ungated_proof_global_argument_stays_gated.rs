// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The proof passes a reference to the global `G`, which the body can name: the body only reads
//! when its argument is `G`, and writes otherwise, which no execution of the proof runs. The
//! separate check fails for a pointer into a global, and the record does not count the proof
//! (GATED). Miri: the caller's call writes through `px`, which disables `s`, and reading `s` is
//! undefined behavior.

static mut G: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(r)))]
fn f(r: &mut u8) -> u8 {
    if r as *mut u8 != &raw mut G {
        *r = 9;
    }
    *r
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let r = unsafe { &mut *(&raw mut G) };
    *r = kani::any();
    let _ = f(r);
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
