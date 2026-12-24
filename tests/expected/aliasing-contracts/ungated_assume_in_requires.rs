// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A precondition that assumes: the stub evaluates it, and the assumption cuts the caller's
//! executions with `k != 1`, where the undefined behavior after the call is. The ungated mode keeps
//! a stub GATED where its clauses may reach `kani::assume`. The clause effect check reports the
//! assumption as a failure of the clause in both harnesses too.

#[kani::requires({ kani::assume(k == 1); true })]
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
