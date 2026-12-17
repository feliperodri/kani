// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The harness calls `set` twice, then reads through `s`, which the first call's write disabled:
//! undefined behavior. The first call touches `x`, so the second fails as undecided at its start:
//! the stub soundness proof covers the calls of a harness only up to the first one that touches the
//! byte.

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
fn set(p: &mut u8) {
    *p = 1;
}

#[kani::proof_for_contract(set)]
fn check_set() {
    let mut x: u8 = kani::any();
    let raw = &raw mut x;
    let s: &u8 = unsafe { &*raw };
    set(unsafe { &mut *raw });
    set(unsafe { &mut *raw });
    let _v = *s;
}
