// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z unstable-options -Z aliasing-footprints-ungated --cbmc-args --object-bits 12

//! In the ungated mode, the exclusion list does not keep the stub of a function whose body has a
//! loop with a contract gated: the loop theorems carry the proof's checks through the loop's
//! abstraction. The proof of the footprint `wr(p)` of a loop that writes through its raw pointer
//! argument verifies: the loop's only uses of the pointer access its pointee, so its writes
//! activate only the slots above it, and the head keeps the most general caller's other slots at
//! the byte, such as an interior-mutable Reserved one, which no foreign write disables. The caller,
//! which reads the byte after the call, verifies through the stub (Miri: no undefined behavior).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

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

#[kani::proof_for_contract(fill)]
#[kani::pointer_harness(1)]
fn check_fill() {
    let mut a: u8 = kani::any();
    let n: u8 = kani::any();
    unsafe { fill(&raw mut a, n) };
}

#[kani::proof]
#[kani::stub_verified(fill)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    unsafe { fill(px, 2) };
    let _v = unsafe { *px };
}
