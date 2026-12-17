// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Nine pointer arguments: the ninth gets no tag from the caller, so it is unknown while the first,
//! passed from the same variable, is known. The stub soundness proof's havoc of unknown arguments
//! needs arguments from one variable to be all unknown or all known: the proof fails closed.

#[kani::footprint(rd(p0))]
unsafe fn first(
    p0: *const u8,
    p1: *const u8,
    p2: *const u8,
    p3: *const u8,
    p4: *const u8,
    p5: *const u8,
    p6: *const u8,
    p7: *const u8,
    p8: *const u8,
) -> u8 {
    let _ = (p1, p2, p3, p4, p5, p6, p7, p8);
    unsafe { *p0 }
}

#[kani::proof_for_contract(first)]
fn check_first() {
    let x: u8 = kani::any();
    let p = &x as *const u8;
    let o: u8 = kani::any();
    let r = &o as *const u8;
    let _ = unsafe { first(p, r, r, r, r, r, r, r, p) };
}
