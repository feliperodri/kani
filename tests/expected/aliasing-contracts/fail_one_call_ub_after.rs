// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `fail_two_calls_ub_after` with one call: the read through `s` after it is undecided, as every
//! access to memory the call touched.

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
    let _v = *s;
}
