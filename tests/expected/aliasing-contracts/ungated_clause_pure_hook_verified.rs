// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of the hooks in clauses: a precondition's helper calls `kani::cover!` and reads its
//! pointer argument's address only; the caller verifies. Miri: no undefined behavior.

#[cfg(kani)]
fn allowed(p: *const u8) -> bool {
    kani::cover!(true);
    !p.is_null()
}

#[cfg_attr(kani, kani::requires(allowed(p)))]
#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn peek(p: *const u8) -> u8 {
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(peek)]
#[kani::pointer_harness(1)]
fn check_peek() {
    let a: u8 = kani::any();
    let _ = unsafe { peek(&raw const a) };
}

fn caller_body(v: u8) {
    let mut x = v;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _v = unsafe { peek(px) };
    let _w = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(peek)]
fn caller() {
    caller_body(kani::any())
}

fn main() {
    caller_body(2)
}
