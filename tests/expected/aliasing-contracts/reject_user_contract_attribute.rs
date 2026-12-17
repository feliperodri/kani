// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The attributes of the contract machinery identify bodies that the checks treat apart (no entry
//! retags, specifications): code cannot write them.

#[kanitool::is_contract_generated(check)]
fn not_machinery(p: &mut u8) {
    *p = 1;
}

#[kani::proof]
fn caller() {
    let mut x = 0u8;
    not_machinery(&mut x);
}
