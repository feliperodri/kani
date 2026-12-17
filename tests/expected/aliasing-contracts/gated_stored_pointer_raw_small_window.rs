// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A pointer stored behind a raw pointer argument `pp` whose pointee (8 bytes) does not fit in the
//! generated proof's window (4 bytes): the proof never places `pp` in its buffer, so the pointer
//! it loads is always the harness's `&b`, and the body never writes. In the caller it is `p`,
//! and the body's write disables `s` (undefined behavior), which the stub misses: GATED. The
//! placement check for lifting the gate, which this version does not do, does not read through a
//! raw pointer, which may dangle, so a pointee that may hold pointers makes the argument unknown.

#[kani::footprint(rd(p), rd(pp))]
unsafe fn f(p: *mut u8, pp: *const *const u8) -> u8 {
    if p as *const u8 == unsafe { *pp } {
        unsafe { *p = 9 };
    }
    unsafe { *p }
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(4)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let cell: *const u8 = &raw const b;
    let _ = unsafe { f(&raw mut a, &raw const cell) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let cell: *const u8 = px;
    let _ = unsafe { f(px, &raw const cell) };
    let _v = *s;
}
