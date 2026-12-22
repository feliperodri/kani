// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A second call of the function whose footprint the harness proves, after the contract check of
//! the first call ended: Kani checks the contract of one call per harness, so the call would start
//! a second check (`SECOND_CHECK`). The harness fails, with that reason, on every path that makes
//! the second call.

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
fn set(p: &mut u8) {
    *p = 1;
}

#[kani::proof_for_contract(set)]
fn check_set_twice() {
    let mut x: u8 = kani::any();
    set(&mut x);
    set(&mut x);
}

/// The second call on a path that only some inputs take.
#[kani::proof_for_contract(set)]
fn check_set_twice_some() {
    let mut x: u8 = kani::any();
    let c: bool = kani::any();
    set(&mut x);
    if c {
        set(&mut x);
    }
}
