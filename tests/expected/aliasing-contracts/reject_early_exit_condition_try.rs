// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A `?` in a footprint's condition. The stub evaluates the condition among its checks, before its
//! gate, and the proof before the body. There, a `?` that returned would leave the stub before its
//! gate, and the caller would go on with a result that no havoc produced; the proof would check
//! nothing where `c` is `None`. The caller was VERIFIED in both modes, while its read through `s`
//! is undefined behavior (Miri: UB, "read access ... is forbidden"): `f` writes through `p`, which
//! disables `s`. The contract macros now reject the `?`, with a compile error.

#[kani::footprint(if c? { wr(p) } else { wr(p) })]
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
