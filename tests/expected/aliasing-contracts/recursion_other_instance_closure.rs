// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A generic target over a closure type: the harness passes a closure that calls another instance
//! of the target. The call of the other instance fails closed (its body would run inside the
//! proof).

#[kani::footprint(rd(r))]
#[kani::modifies(r)]
fn with<F: FnOnce(&mut u8)>(r: &mut u8, k: F) {
    k(r)
}

mod proofs {
    use super::*;
    #[kani::proof_for_contract(with)]
    fn check_with() {
        let mut x: u8 = kani::any();
        with(&mut x, |q| with(q, |z| *z = 4));
    }
}
