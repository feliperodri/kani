// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the stub of a footprint (`rd(p)`) whose function only reads through a raw
//! pointer argument in a loop with a contract that runs any number of iterations passes its gate,
//! and its events are the caller's: the caller writes through a mutable reference to the byte, made
//! from the pointer before the call; the stub's read froze it, and Kani reports the write (Miri:
//! undefined behavior at the write). The proof verifies.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(p))]
unsafe fn xor_n(p: *const u8, n: u8) -> u8 {
    let mut acc: u8 = 0;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n)]
    #[kani::loop_modifies(&i, &acc)]
    while i < n {
        acc ^= unsafe { *p };
        i += 1;
    }
    acc
}

#[kani::proof_for_contract(xor_n)]
#[kani::pointer_harness(1)]
fn check_xor_n() {
    let a: u8 = kani::any();
    let _ = unsafe { xor_n(&raw const a, kani::any()) };
}

#[kani::proof]
#[kani::stub_verified(xor_n)]
fn caller() {
    let mut x: u8 = 3;
    let p = &raw mut x;
    let r = unsafe { &mut *p };
    *r = 1;
    let _ = unsafe { xor_n(p, 2) };
    *r = 5;
}
