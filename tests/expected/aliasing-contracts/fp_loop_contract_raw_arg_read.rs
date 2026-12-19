// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A raw-pointer argument read in a loop with a contract, with its true footprint `rd(p)`. The
//! loop's root for the pointer counts for the pointer's whole allocation, so the head may
//! initialize the caller's protected node at a byte that no iteration reads, which the footprint
//! rightly does not do there. The proof fails (a precision limit, as for a pointer made before the
//! loop; Miri: no undefined behavior). The same reads through a shared reference, or without the
//! loop, verify.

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
