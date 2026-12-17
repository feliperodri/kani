// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_cell_of --cbmc-args --object-bits 12

//! A kept shared reference at `UnsafeCell` bytes is a `Cell`: it has no node of its own and acts
//! through the reborrow `m` above it, which no run of the stub watches. Footprints do not yet
//! describe a kept `Cell` below a reference the function created: the proof fails closed.

use std::cell::Cell;

#[kani::footprint(rd(v), returns(keep_shr(v)))]
unsafe fn cell_of(v: *mut Cell<u8>) -> *const Cell<u8> {
    let m: &mut Cell<u8> = unsafe { &mut *v };
    let k: &Cell<u8> = &*m;
    k as *const Cell<u8>
}

#[kani::proof_for_contract(cell_of)]
fn check_cell_of() {
    let mut c = Cell::new(kani::any::<u8>());
    let _ = unsafe { cell_of(&raw mut c) };
}
