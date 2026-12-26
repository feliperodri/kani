// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the stub of a footprint (`rd(x), wr(x)`) whose function reads through a
//! `&mut` argument in a loop with a contract and writes through it after the loop passes its gate,
//! and its events are the caller's: the caller reads through a shared reference it made before
//! the call, which the stub's write disables, and Kani reports the read (Miri: undefined behavior
//! at the read). The proof verifies.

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

#[kani::proof_for_contract(double)]
#[kani::pointer_harness(1)]
fn check_double() {
    let mut b: u8 = kani::any();
    double(&mut b);
}

#[kani::proof]
#[kani::stub_verified(double)]
fn caller() {
    let mut x = 3u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    double(unsafe { &mut *px });
    let _v = *s;
}
