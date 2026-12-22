// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A precondition's helper calls `kani::arbitrary::slice_validity_assume`, which Kani lowers to an
//! assumption. The clause walk counts a Kani hook as an effect unless it is one of those that
//! neither assume nor write (GATED). Miri: the read through `s` after the write is undefined
//! behavior.

#[cfg(kani)]
fn allowed(p: *const u8) -> bool {
    kani::arbitrary::slice_validity_assume::<bool>(p, 1);
    true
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
    if x == 2 {
        unsafe { *px = 3 };
        let _w = *s;
    }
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
