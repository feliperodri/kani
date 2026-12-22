// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The body compares `p` with the address of a static, which it names, and writes only where they
//! are equal. A proof's pointers are never into a global, so the proof never writes. The caller
//! passes `&raw mut X`: a pointer into a global, which the gate does not cover (GATED). Miri: the
//! write through `p` disables `s`, and reading `s` is undefined behavior.

static mut X: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn f(p: *mut u8) -> u8 {
    if p == &raw mut X {
        unsafe { *p = 9 };
    }
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw mut a) };
}

fn caller_body() {
    let px = &raw mut X;
    let s: &u8 = unsafe { &*px };
    let _ = unsafe { f(px) };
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
