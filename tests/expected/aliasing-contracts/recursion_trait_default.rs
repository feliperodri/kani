// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Recursion through a default method of the type parameter's trait, statically dispatched.
//! Kani detects it and replaces the inner call by the target's footprint stub, whose gate fails
//! inside the proof.

trait Walk: Sized {
    fn walk(&mut self, n: u8) {
        step(self, n)
    }
    fn bump(&mut self);
}
impl Walk for u8 {
    fn bump(&mut self) {
        *self = self.wrapping_add(1);
    }
}

#[kani::footprint(if n > 0 { rd(t), wr(t) })]
#[kani::requires(n <= 2)]
#[kani::modifies(t)]
fn step<T: Walk>(t: &mut T, n: u8) {
    if n > 0 {
        t.bump();
        t.walk(n - 1);
    }
}

mod proofs {
    use super::*;
    #[kani::proof_for_contract(step)]
    fn check_step() {
        let mut x: u8 = kani::any();
        step::<u8>(&mut x, kani::any());
    }
}
