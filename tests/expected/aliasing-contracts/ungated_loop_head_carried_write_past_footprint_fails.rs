// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, a footprint loop that carries a written raw pointer: the loop writes both
//! bytes of the array through the carried pointer, the footprint (`wr(p.bytes[0..1])`) names only
//! the first. The proof fails, and the caller, which writes through a mutable reference to the
//! second byte after the call (Miri: undefined behavior at that write), is GATED. A carried
//! pointer's root is never exact, so the head keeps the wider set of slots its writes may
//! activate, the same set the carried roots' clause reads, and the first head assumes nothing
//! that would prune the run.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(wr(p.bytes[0..1]))]
#[kani::modifies(p)]
unsafe fn zero_two(p: *mut [u8; 2]) {
    let mut q = p as *mut u8;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2 && q == (p as *mut u8).wrapping_add(i as usize))]
    #[kani::loop_modifies(&i, &q, p)]
    while i < 2 {
        unsafe { *q = 0 };
        q = q.wrapping_add(1);
        i += 1;
    }
}

#[kani::proof_for_contract(zero_two)]
#[kani::pointer_harness(2)]
fn check_zero_two() {
    let mut a: [u8; 2] = kani::any();
    unsafe { zero_two(&raw mut a) };
}

#[kani::proof]
#[kani::stub_verified(zero_two)]
fn caller() {
    let mut a = [1u8, 2u8];
    let p = &raw mut a;
    let r = unsafe { &mut (*p)[1] };
    *r = 3;
    unsafe { zero_two(p) };
    *r = 4;
}
