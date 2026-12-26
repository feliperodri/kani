// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A raw-pointer argument read in a loop with a contract, with its true footprint `rd(p)`. The
//! loop reads the pointer from the argument in each iteration and only accesses its pointee, so
//! the loop's root for the pointer counts only there: the head leaves the caller's nodes at the
//! other bytes of the allocation as they are, and the proof verifies (Miri: no undefined behavior),
//! as the same reads through a shared reference, or without the loop, do. A pointer made before
//! the loop and read at offsets stays a precision limit (`fp_loop_contract_hoisted_ptr`).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(p))]
pub unsafe fn read_rd(p: *const u8) -> u8 {
    let mut acc = 0u8;
    let mut i = 0u8;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        acc ^= unsafe { *p };
        i += 1;
    }
    acc
}

#[kani::proof_for_contract(read_rd)]
fn check_rd() {
    let x: u8 = kani::any();
    let _ = unsafe { read_rd(&raw const x) };
}
