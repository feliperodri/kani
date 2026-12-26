// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the proofs of footprints (`wr(x)`) whose functions write through a raw
//! pointer argument in a loop with a contract verify, twice and `n` times (with the footprint
//! `wr(p)` for every `n`): the loop's uses of the pointer access only its pointee, so its writes
//! activate only the slots above it, and the head keeps the caller's other slots at the byte. The
//! callers read the byte after the call, and every harness verifies (Miri: no undefined behavior).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(wr(x))]
#[kani::modifies(x)]
unsafe fn set_twice(x: *mut u8) {
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, x)]
    while i < 2 {
        unsafe { *x = i };
        i += 1;
    }
}

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn fill(p: *mut u8, n: u8) {
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n)]
    #[kani::loop_modifies(&i, p)]
    while i < n {
        unsafe { *p = i };
        i += 1;
    }
}

#[kani::proof_for_contract(set_twice)]
#[kani::pointer_harness(1)]
fn check_set_twice() {
    let mut b: u8 = kani::any();
    unsafe { set_twice(&raw mut b) };
}

#[kani::proof_for_contract(fill)]
#[kani::pointer_harness(1)]
fn check_fill() {
    let mut a: u8 = kani::any();
    let n: u8 = kani::any();
    unsafe { fill(&raw mut a, n) };
}

#[kani::proof]
#[kani::stub_verified(set_twice)]
fn caller_set_twice() {
    let mut x = 0u8;
    let px = &raw mut x;
    unsafe { set_twice(px) };
    let _v = unsafe { *px };
}

#[kani::proof]
#[kani::stub_verified(fill)]
fn caller_fill() {
    let mut x = 0u8;
    let px = &raw mut x;
    unsafe { fill(px, 2) };
    let _v = unsafe { *px };
}
