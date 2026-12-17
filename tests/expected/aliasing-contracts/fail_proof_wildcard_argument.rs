// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The proof's harness passes a pointer of a wildcard tree. The havoc of the most general caller
//! has no wildcard tree, so the proof would check the accesses through it as through a pointer
//! below no slot, one placement of the argument and not all: the call fails as undecided (item D of
//! the stub proof). No undefined behavior (Miri PASS).

#[kani::footprint(rd(p))]
unsafe fn load(p: *const u8) -> u8 {
    unsafe { *p }
}

#[kani::proof_for_contract(load)]
fn check_load() {
    let x: u8 = kani::any();
    let addr = (&x as *const u8).expose_provenance();
    let q = core::ptr::with_exposed_provenance::<u8>(addr);
    // A reference made from a pointer created from an integer: a node of a wildcard tree.
    let r = unsafe { &*q };
    unsafe { load(r as *const u8) };
}
