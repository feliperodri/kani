// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the proof of a footprint (`rd(x)`) whose function reads, in a loop with a
//! contract, the byte after its raw pointer argument's pointee fails: the loop reaches the byte
//! through an offset of the pointer, so the loop's root counts for the whole buffer, and the
//! footprint does not cover the read. The caller writes through a mutable reference to that byte
//! after the call; the read froze it (Miri: undefined behavior at the write), and the caller, whose
//! stub's proof fails, fails too.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(x))]
unsafe fn peek_next(x: *const u8) -> u8 {
    let mut i: u8 = 0;
    let mut s: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        s = s.wrapping_add(unsafe { *x.add(1) });
        i += 1;
    }
    s
}

#[kani::proof_for_contract(peek_next)]
#[kani::pointer_harness(1)]
fn check_peek_next() {
    let b: [u8; 2] = kani::any();
    unsafe { peek_next(&raw const b as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(peek_next)]
fn caller() {
    let mut a = [1u8, 2u8];
    let p = &raw mut a as *mut u8;
    let r = unsafe { &mut *p.add(1) };
    *r = 1;
    let _s = unsafe { peek_next(p) };
    *r = 5;
}
