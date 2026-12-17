// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

#[kani::footprint(returns(ret.1 = same(ret.0)))]
fn pair(p: *mut u8) -> (*mut u8, *mut u8) {
    (p, p)
}

#[kani::proof_for_contract(pair)]
fn check_pair() {
    let mut x: u8 = kani::any();
    let _ = pair(&raw mut x);
}
