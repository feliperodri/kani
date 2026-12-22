// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The footprint `rd(q)` is proved by a generated harness of a window of one byte, where `q` is
//! never one byte after `p`; the body writes `*p` only then. The caller's placement spans two
//! bytes, which no proof ran, so the gate's placement check fails and the caller is GATED (a body
//! can branch on where its pointers are, so no proof covers a placement it did not run).

#[kani::footprint(rd(q))]
unsafe fn peek_unless_next(p: *mut u8, q: *const u8) -> u8 {
    // A write only where `q` is one byte after `p`, which no placement of a window of one byte
    // has.
    if p.wrapping_add(1) as *const u8 == q {
        unsafe { *p = 0 };
    }
    unsafe { *q }
}

#[kani::proof_for_contract(peek_unless_next)]
#[kani::pointer_harness(1)]
fn check_peek_unless_next() {
    let mut x: u8 = kani::any();
    let y: u8 = kani::any();
    unsafe { peek_unless_next(&raw mut x, &raw const y) };
}

#[kani::proof]
#[kani::stub_verified(peek_unless_next)]
fn caller() {
    let mut a = [7u8; 2];
    let p = a.as_mut_ptr();
    let s = unsafe { &*p };
    let q = unsafe { p.add(1) } as *const u8;
    let _v = unsafe { peek_unless_next(p, q) };
    let _w = *s;
}
