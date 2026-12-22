// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options -Z aliasing-footprints-ungated --cbmc-args --object-bits 12

//! A kept `Cell` below a reference the function creates, the shape of a `Cell` member of a declared
//! node (which footprints cannot declare yet): the end check fails closed, so no proof passes, and
//! the caller's stub stays GATED in the ungated mode.

use std::cell::Cell;

#[kani::footprint(rd(v), returns(keep_shr(v)))]
#[kani::ensures(|k: &*const Cell<u8>| *k == v as *const Cell<u8>)]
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

#[kani::proof]
#[kani::stub_verified(cell_of)]
fn caller() {
    let mut c = Cell::new(0u8);
    let k = unsafe { cell_of(&raw mut c) };
    unsafe { (*k).set(1) };
}
