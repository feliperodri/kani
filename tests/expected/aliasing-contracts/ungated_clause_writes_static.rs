// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A precondition that sets a static, which the caller tests after the call: the stub runs the
//! clause, the program does not. The clause walk now rejects writes outside the frames it visits:
//! GATED. The clause effect check reports the write in both harnesses too.

static mut SEEN: bool = false;

fn note(_k: u8) -> bool {
    unsafe { SEEN = true };
    true
}

#[kani::requires(note(k))]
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
    let _v = unsafe { peek(px, 0) };
    if unsafe { !SEEN } {
        unsafe { *px = 2 };
        let _w = *s;
    }
}
