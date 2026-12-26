// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! `ungated_loop_carried_ref_moved_in_exiting_iteration_fp_ub` with the written `&mut` `m` in another
//! allocation: the iteration that leaves the loop still reborrows the carried shared reference `r`
//! at `buf[1]`, but no access of the loop reaches `m`, so the write through it after the loop is
//! allowed (Miri: no undefined behavior), and the proof and its caller verify. (With `m` in
//! `buf`, the checks report the write through `m` after the loop even where the loop moves `r`
//! only within `buf[0]`: a false alarm, which their report labels as computed after a loop's head.)

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(s))]
fn f(s: &u8) -> u8 {
    let mut buf = [0u8; 2];
    let mut other = 0u8;
    let base: *mut u8 = &raw mut buf as *mut u8;
    let m: &mut u8 = &mut other;
    *m = 1;
    let mut r: &u8 = unsafe { &*base };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 1 && core::ptr::eq(r as *const u8, base as *const u8))]
    #[kani::loop_modifies(&i, &r)]
    while i < 2 {
        let _v = *r;
        if i == 1 {
            r = unsafe { &*(r as *const u8).add(1) };
            let _w = *r;
            break;
        }
        i += 1;
    }
    *m = 2;
    i.wrapping_add(*s)
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let b: u8 = kani::any();
    let _ = f(&b);
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let a = 1u8;
    let _ = f(&a);
}
