// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The harness calls the function under verification only inside another function's
//! precondition, which runs its original body in specification mode: the proof's check never
//! runs. The footprint is false (`rd(a)`; the body reads `b` too): the harness fails closed.

#[kani::footprint(rd(a))]
unsafe fn peek(a: *const u8, b: *const u8) -> u8 {
    unsafe { *a ^ *b }
}

#[kani::requires(unsafe { peek(a, b) } == unsafe { *a ^ *b })]
unsafe fn user(a: *const u8, b: *const u8) -> u8 {
    0
}

mod proofs {
    use super::*;
    #[kani::proof_for_contract(peek)]
    fn check_in_clause() {
        let x: u8 = kani::any();
        let y: u8 = kani::any();
        let _ = unsafe { user(&raw const x, &raw const y) };
    }
}
