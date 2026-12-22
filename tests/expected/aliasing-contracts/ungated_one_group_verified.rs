// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `ungated_two_groups_stays_gated`, with only `x` holding two of the call's pointers: `q0`
//! and `q1` are each alone. The proof's executions with `p0`, `p1` in the window and `q0`,
//! `q1` its own separate bytes have the caller's allocations: VERIFIED (Miri: no undefined
//! behavior).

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
    let y0 = 9u8;
    let y1 = 10u8;
    let px = x.as_ptr();
    let _v = unsafe { f(px, px.wrapping_add(1), &raw const y0, &raw const y1) };
}
