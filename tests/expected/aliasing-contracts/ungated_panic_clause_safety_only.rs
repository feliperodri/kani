// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --prove-safety-only --cbmc-args --object-bits 12

//! With `--prove-safety-only`, a panic is an assumption: a precondition that panics cuts the
//! caller's executions, and a proof's panicking executions are not reported. The stub's gate
//! fails where the stub starts, and the ungated mode counts no footprint proof from such a run:
//! GATED. The clause effect check reports the precondition's panic as a failure of the clause in
//! both harnesses, which `--prove-safety-only` does not assume away.

fn allowed(k: u8) -> bool {
    assert!(k == 1);
    true
}

#[kani::requires(allowed(k))]
#[kani::footprint(rd(p))]
unsafe fn peek(p: *const u8, k: u8) -> u8 {
    unsafe { *p }
}

#[kani::proof_for_contract(peek)]
fn check_peek() {
    let a: u8 = kani::any();
    unsafe { peek(&a, kani::any()) };
}

#[kani::proof]
#[kani::stub_verified(peek)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let k: u8 = kani::any();
    let _v = unsafe { peek(px, k) };
    if k == 0 {
        unsafe { *px = 2 };
        let _w = *s;
    }
}
