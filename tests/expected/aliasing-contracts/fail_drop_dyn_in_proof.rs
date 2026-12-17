// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint proof fails closed at a drop of a value that may hold a trait object: the drop calls
//! the object's drop through its vtable, code the harness chose. Here the harness passes `None`,
//! which drops nothing, and the proof still fails closed.

trait Shape {
    fn sides(&self) -> u8 {
        0
    }
}

#[kani::footprint()]
#[kani::requires(true)]
fn discard(o: Option<Box<dyn Shape>>) {
    drop(o);
}

#[kani::proof_for_contract(discard)]
fn check_discard() {
    discard(None);
}
