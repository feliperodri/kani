// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness aliased_call --cbmc-args --object-bits 12

//! A shared reference at its `UnsafeCell` bytes has no protector there: it is an unprotected
//! source, and with a raw pointer to the same byte, a second one, the stub fails closed. The body's
//! write through the `Cell` disables its reborrow of `q`: undefined behavior that the stub, which
//! writes through `q` itself, would miss.

use std::cell::Cell;

#[kani::footprint(rd(q), wr(c), wr(q))]
#[kani::modifies(c.as_ptr(), q)]
unsafe fn cell_then_raw(c: &Cell<u8>, q: *mut u8) {
    let r = unsafe { &mut *q };
    c.set(1);
    *r = 2;
}

#[kani::proof_for_contract(cell_then_raw)]
fn check_cell_then_raw() {
    let x = Cell::new(kani::any::<u8>());
    let mut y: u8 = kani::any();
    unsafe { cell_then_raw(&x, &raw mut y) };
}

#[kani::proof]
#[kani::stub_verified(cell_then_raw)]
fn aliased_call() {
    let x = Cell::new(0u8);
    let q = x.as_ptr();
    unsafe { cell_then_raw(&x, q) };
}
