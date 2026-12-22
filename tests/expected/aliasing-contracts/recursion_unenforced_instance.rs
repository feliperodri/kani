// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The first contract check starts on an instance whose `modifies` clause Kani does not enforce:
//! Kani enforces the clause of one instance per harness, picked on the call graph (`reset::<i8>`,
//! first by name), while the harness checks `reset::<u8>` at run time, on the only path that its
//! assumption leaves (`UNENFORCED_CHECK`). The harness fails with that reason.

trait Zero {
    fn zero() -> Self;
}

impl Zero for u8 {
    fn zero() -> Self {
        0
    }
}

impl Zero for i8 {
    fn zero() -> Self {
        0
    }
}

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
fn reset<T: Zero>(p: &mut T) {
    *p = T::zero();
}

#[kani::proof_for_contract(reset)]
fn check_reset_other_instance() {
    let c: bool = kani::any();
    kani::assume(!c);
    if c {
        let mut a: i8 = kani::any();
        reset(&mut a);
    } else {
        let mut b: u8 = kani::any();
        reset(&mut b);
    }
}
