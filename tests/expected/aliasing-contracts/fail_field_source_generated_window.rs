// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The generated pointer harness places the raw pointer arguments only: a field source of a
//! by-value argument (`w.r`) keeps the pointer that the harness made, so no execution of the proof
//! had `w.r` and `q` reach one byte. The harness's exception to the placement check does not apply
//! where such a source is present, and the caller, which passes `w.r` and `q` into one byte, fails
//! closed (Miri: UB, "write access ... is forbidden": `r`, reborrowed from `*w.r`, is disabled by
//! the write through `q`). Before, the exception applied, and the caller was only GATED.

struct W {
    r: *mut [u8; 2],
}

#[kani::footprint(wr(w.r.bytes[0..1]), wr(q))]
#[kani::modifies(w.r, q)]
unsafe fn f(w: W, q: *mut u8) {
    unsafe {
        let r: &mut u8 = &mut (*w.r)[0];
        *q = 1;
        *r = 2;
    }
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(4)]
fn check_f() {
    let mut x: [u8; 2] = kani::any();
    let mut y: u8 = kani::any();
    unsafe { f(W { r: &raw mut x }, &raw mut y) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut x = [0u8; 2];
    let px = &raw mut x;
    unsafe { f(W { r: px }, px as *mut u8) };
}
