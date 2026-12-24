// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A footprint whose generated proof verifies, and a caller that relies on its stub, at a
//! placement the proof covers (one pointer, in an allocation of its own). Another harness has a
//! loop with a contract, so that the compiler reads every variable that changes how it instruments
//! such loops. In the ungated mode the caller verifies unless the compiler read an environment
//! variable that can change the code it builds (`../check.sh`).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(p))]
unsafe fn read(p: *const u8) -> u8 {
    unsafe { *p }
}

#[kani::proof_for_contract(read)]
#[kani::pointer_harness(1)]
fn check_read() {
    let a: u8 = kani::any();
    unsafe { read(&a) };
}

#[kani::proof]
#[kani::stub_verified(read)]
fn caller() {
    let a: u8 = 1;
    let _ = unsafe { read(&a) };
}

#[kani::proof]
fn loop_with_contract() {
    let mut i = 0u8;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        i += 1;
    }
}
