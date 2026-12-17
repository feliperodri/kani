// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A `?` in an `old` value. The stub and the proof evaluate the `old` values of a postcondition
//! written after the footprint with the preconditions, before their checks start: a `?` that
//! returned would leave both early, as in `reject_early_exit_condition_try.rs` (the caller was
//! VERIFIED; Miri: UB). The contract macros now reject the `?`, with a compile error.

#[kani::footprint(wr(p))]
#[kani::ensures(|_r: &Option<u8>| old(c?) || true)]
#[kani::modifies(p)]
unsafe fn f(p: *mut u8, c: Option<bool>) -> Option<u8> {
    unsafe { *p = 9 };
    Some(1)
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let c: Option<bool> = kani::any();
    let _ = unsafe { f(&raw mut a, c) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let _r = unsafe { f(px, None) };
    let _v = *s;
}
