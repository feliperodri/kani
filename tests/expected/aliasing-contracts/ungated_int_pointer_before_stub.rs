// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer created from an integer exists at the stub's gate: outside the fragment the stub
//! soundness proof covers, so the run stays GATED although the placement is covered.

#[kani::footprint(wr(r), rd(p))]
#[kani::modifies(r)]
unsafe fn write_then_read(r: &mut u8, p: *const u8) -> u8 {
    *r = 1;
    unsafe { *p }
}

// Separate allocations: a harness without undefined behavior. The proof's havoc covers every
// state of a caller; a placement where the footprint's own accesses are undefined behavior is
// the caller's to avoid, which the stub checks.
#[kani::proof_for_contract(write_then_read)]
fn check_write_then_read() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { write_then_read(&mut a, &b as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(write_then_read)]
fn int_pointer_first() {
    let mut x = 0u8;
    let y = 5u8;
    let addr = (&y as *const u8).expose_provenance();
    let q = core::ptr::with_exposed_provenance::<u8>(addr);
    let _v = unsafe { write_then_read(&mut x, &y as *const u8) };
    let _ = q;
}
