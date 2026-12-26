// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the proof of a footprint (`rd(p)`) whose function only reads through a raw
//! pointer argument in a loop with a contract that runs any number of iterations verifies: the loop's
//! head reads the argument's pointer through the modifies wrapper's capture of it, and the loop's only
//! uses of the pointer access its pointee, so the root counts only there. The caller holds a shared
//! reference across the call and reads through it after, and both harnesses verify (Miri: no
//! undefined behavior).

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
    let x: u8 = 3;
    let r = &x;
    let _ = unsafe { xor_n(&raw const x, 2) };
    let _v = *r;
}
