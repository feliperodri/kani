// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness use_set_helper --cbmc-args --object-bits 12

//! A stub of a footprint whose proof used `#[kani::stub]` fails: the proof trusted the replacement.

fn helper(x: u8) -> u8 {
    x
}

fn helper_stub(_x: u8) -> u8 {
    0
}

#[kani::footprint(wr(r))]
#[kani::modifies(r)]
fn set_helper(r: &mut u8) {
    *r = helper(1);
}

#[kani::proof_for_contract(set_helper)]
#[kani::stub(helper, helper_stub)]
fn check_set_helper() {
    let mut x: u8 = kani::any();
    set_helper(&mut x);
}

#[kani::proof]
#[kani::stub_verified(set_helper)]
fn use_set_helper() {
    let mut x = 0u8;
    set_helper(&mut x);
}
