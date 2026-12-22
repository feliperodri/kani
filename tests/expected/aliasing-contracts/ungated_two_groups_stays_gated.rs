// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! Two allocations at the caller each hold two of the call's pointers: `p0`, `p1` adjacent in
//! `x`, and `q0 == q1` in `y`. The generated harness has one buffer and its own pointers are
//! each alone, so no execution of the proof has both pairs in two allocations: with a two-byte
//! window they cannot both fit. The body computes `q0.offset_from(p0)` only when both pairs are
//! as at the caller and `q0` is neither `p0` nor `p1`, which is undefined behavior at the caller
//! (Miri) and never reached by the proof. At most one allocation may hold two or more of the
//! call's pointers: GATED.

#[kani::footprint(rd(p0), rd(p1), rd(q0), rd(q1))]
unsafe fn f(p0: *const u8, p1: *const u8, q0: *const u8, q1: *const u8) -> isize {
    let mut d = 0;
    if p1 == p0.wrapping_add(1) && q0 == q1 && q0 != p0 && q0 != p1 {
        d = unsafe { q0.offset_from(p0) };
    }
    unsafe { d + (*p0 as isize) + (*p1 as isize) + (*q0 as isize) + (*q1 as isize) }
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(2)]
fn check_f() {
    let a0: u8 = kani::any();
    let a1: u8 = kani::any();
    let b0: u8 = kani::any();
    let b1: u8 = kani::any();
    let _ = unsafe { f(&raw const a0, &raw const a1, &raw const b0, &raw const b1) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let x = [7u8, 8u8];
    let y = [9u8];
    let px = x.as_ptr();
    let py = y.as_ptr();
    let _v = unsafe { f(px, px.wrapping_add(1), py, py) };
}
