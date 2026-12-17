// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The control of `fail_two_calls_ub_after`: one call and no use of `s` after it. The rule for
//! later calls does not apply, and the proof passes.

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
    let _ = s;
}
