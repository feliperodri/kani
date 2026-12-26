// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the stub of a footprint (`rd(x)`) whose function reads through a raw
//! pointer argument in a loop with a contract passes its gate, and its events are the caller's:
//! the caller writes through a mutable reference to the byte the function reads, which the
//! stub's read froze, and Kani reports the write (Miri: undefined behavior at the write). The
//! proof verifies.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(x))]
unsafe fn sum2(x: *const u8) -> u8 {
    let mut i: u8 = 0;
    let mut s: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        s = s.wrapping_add(unsafe { *x });
        i += 1;
    }
    s
}

#[kani::proof_for_contract(sum2)]
#[kani::pointer_harness(1)]
fn check_sum2() {
    let b: u8 = kani::any();
    unsafe { sum2(&raw const b) };
}

#[kani::proof]
#[kani::stub_verified(sum2)]
fn caller() {
    let mut a = [1u8, 2u8];
    let p = &raw mut a as *mut u8;
    let r = unsafe { &mut *p };
    *r = 1;
    let _s = unsafe { sum2(p) };
    *r = 5;
}
