// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Proofs of a false footprint (`rd(a)`; the body reads `*b` too) whose harnesses call the
//! function on some paths only: the footprint is checked on the paths with a call, and each
//! harness fails.

#[kani::footprint(rd(a))]
unsafe fn peek(a: *const u8, b: *const u8) -> u8 {
    unsafe { *a ^ *b }
}

mod proofs {
    use super::*;

    #[kani::proof_for_contract(peek)]
    fn check_cond() {
        let x: u8 = kani::any();
        let y: u8 = kani::any();
        if kani::any() {
            let _ = unsafe { peek(&raw const x, &raw const y) };
        }
    }

    #[kani::proof_for_contract(peek)]
    fn check_early_return() {
        let x: u8 = kani::any();
        let y: u8 = kani::any();
        if kani::any::<bool>() {
            return;
        }
        let _ = unsafe { peek(&raw const x, &raw const y) };
    }
}
