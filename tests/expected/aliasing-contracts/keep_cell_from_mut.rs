// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_as_cell --cbmc-args --object-bits 12

//! The same through `Cell::from_mut`, with no interior-mutable reborrow: the reborrow `m` is a
//! plain Reserved, and still no stub run watches it.

use std::cell::Cell;

#[kani::footprint(rd(v), returns(keep_shr(v)))]
unsafe fn as_cell(v: *mut u8) -> *const Cell<u8> {
    let m: &mut u8 = unsafe { &mut *v };
    let k: &Cell<u8> = Cell::from_mut(m);
    k as *const Cell<u8>
}

#[kani::proof_for_contract(as_cell)]
fn check_as_cell() {
    let mut x: u8 = kani::any();
    let _ = unsafe { as_cell(&raw mut x) };
}
