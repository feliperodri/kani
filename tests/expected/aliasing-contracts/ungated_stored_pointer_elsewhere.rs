// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of `ungated_stored_pointer_behind_ref`: the pointer stored behind the reference
//! points to another local, so only `p` points into `x`, one pointer per allocation, and the body
//! never writes. The placement check covers the call, but the escape bit, set where `h` stores
//! the pointer into `y`, keeps the gate closed where `y` is the tracked object (GATED): the cost
//! of the escape bit, which does not tell the stored pointers that the placement check counts.

struct H {
    r: *const u8,
}

#[kani::footprint(rd(p))]
unsafe fn f(p: *mut u8, h: &H) -> u8 {
    if p as *const u8 == h.r {
        unsafe { *p = 9 };
    }
    unsafe { *p }
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let h = H { r: &raw const b };
    let _ = unsafe { f(&raw mut a, &h) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut x = 0u8;
    let y = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let h = H { r: &raw const y };
    let _ = unsafe { f(px, &h) };
    let _v = *s;
}
