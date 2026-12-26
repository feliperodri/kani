// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the proof of a footprint whose function reads through a `&mut` argument
//! in a loop with a contract, and writes through it after the loop, verifies: the write makes the
//! contract's modifies wrapper capture the argument by a unique borrow, through which the loop's
//! head reads the argument's pointer. Once for a byte and once for a slice; the callers read the
//! memory after the call, and every harness verifies (Miri: no undefined behavior).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(x), wr(x))]
#[kani::modifies(x)]
fn double(x: &mut u8) {
    let mut i: u8 = 0;
    let mut s: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        s = s.wrapping_add(*x);
        i += 1;
    }
    *x = s;
}

#[kani::footprint(rd(v), wr(v))]
#[kani::modifies(v)]
fn sum_to_first(v: &mut [u8]) {
    let len = v.len();
    let mut i: usize = 0;
    let mut s: u8 = 0;
    #[kani::loop_invariant(i <= len)]
    while i < len {
        s = s.wrapping_add(v[i]);
        i += 1;
    }
    if len > 0 {
        v[0] = s;
    }
}

#[kani::proof_for_contract(double)]
#[kani::pointer_harness(1)]
fn check_double() {
    let mut b: u8 = kani::any();
    double(&mut b);
}

#[kani::proof_for_contract(sum_to_first)]
#[kani::pointer_harness(2)]
fn check_sum_to_first() {
    let mut a: [u8; 2] = kani::any();
    sum_to_first(&mut a);
}

#[kani::proof]
#[kani::stub_verified(double)]
fn caller_double() {
    let mut x = 3u8;
    let px = &raw mut x;
    double(unsafe { &mut *px });
    let _v = unsafe { *px };
}

#[kani::proof]
#[kani::stub_verified(sum_to_first)]
fn caller_sum_to_first() {
    let mut a = [1u8, 2u8];
    let pa = &raw mut a;
    sum_to_first(unsafe { &mut *pa });
    let _v = unsafe { (*pa)[1] };
}
