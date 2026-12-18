// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Harnesses that expect a panic and call the function under verification only inside another
//! function's precondition, which runs its original body in specification mode: no execution
//! runs the proof's check. The footprint is false (`rd(a)`; the body reads `b` too). Each harness
//! fails closed, whether every path panics (in the harness or in a function it calls) or only
//! some do: the expected panic does not excuse a proof that checks no footprint.

#[kani::footprint(rd(a))]
unsafe fn peek(a: *const u8, b: *const u8) -> u8 {
    unsafe { *a ^ *b }
}

#[kani::requires(unsafe { peek(a, b) } == unsafe { *a ^ *b })]
unsafe fn user(a: *const u8, b: *const u8) -> u8 {
    0
}

fn finish(v: u8) {
    assert!(v == 255, "finish");
}

mod proofs {
    use super::*;

    #[kani::proof_for_contract(peek)]
    #[kani::should_panic]
    fn check_clause_then_panic() {
        let x: u8 = kani::any();
        let y: u8 = kani::any();
        let _ = unsafe { user(&raw const x, &raw const y) };
        panic!("done");
    }

    #[kani::proof_for_contract(peek)]
    #[kani::should_panic]
    fn check_clause_then_callee_panic() {
        let x: u8 = kani::any();
        let y: u8 = kani::any();
        kani::assume(x != 255);
        let _ = unsafe { user(&raw const x, &raw const y) };
        finish(x);
    }

    #[kani::proof_for_contract(peek)]
    #[kani::should_panic]
    fn check_clause_then_maybe_panic() {
        let x: u8 = kani::any();
        let y: u8 = kani::any();
        let _ = unsafe { user(&raw const x, &raw const y) };
        if kani::any() {
            panic!("done");
        }
    }
}
