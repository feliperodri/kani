// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Proofs of a true footprint (`rd(p)`; the body only reads `*p`) whose harnesses call the
//! function on some paths only. The proof needs one execution that checks the footprint, not one
//! on every path: each harness verifies.

#[kani::footprint(rd(p))]
fn get(p: &u8) -> u8 {
    *p
}

mod proofs {
    use super::*;

    #[kani::proof_for_contract(get)]
    fn check_always() {
        let x: u8 = kani::any();
        let _ = get(&x);
    }

    #[kani::proof_for_contract(get)]
    fn check_cond() {
        let x: u8 = kani::any();
        if kani::any() {
            let _ = get(&x);
        }
    }

    #[kani::proof_for_contract(get)]
    fn check_early_return() {
        let x: u8 = kani::any();
        if kani::any::<bool>() {
            return;
        }
        let _ = get(&x);
    }

    #[kani::proof_for_contract(get)]
    #[kani::unwind(3)]
    fn check_loop_maybe_zero() {
        let x: u8 = kani::any();
        let n: u8 = kani::any();
        kani::assume(n <= 1);
        for _ in 0..n {
            let _ = get(&x);
        }
    }
}
