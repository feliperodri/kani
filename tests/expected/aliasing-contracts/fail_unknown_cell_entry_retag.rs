// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The same with a shared reference to `UnsafeCell` bytes (`&Cell<u8>`), whose entry retag reads no
//! byte even where it covers one: undecided too.

use std::cell::Cell;

#[kani::footprint()]
fn peek_first(q: &mut u8, _c: &Cell<u8>) -> u8 {
    *q
}

/// A union whose two fields have bytes: the checks track no pointer in it.
union Hide {
    p: *const Cell<u8>,
    _n: usize,
}

#[kani::proof_for_contract(peek_first)]
fn check_peek_first() {
    let mut a: [Cell<u8>; 2] = [Cell::new(kani::any()), Cell::new(kani::any())];
    let base = &raw mut a as *mut u8;
    let hidden: *const Cell<u8> = unsafe { Hide { p: base.wrapping_add(1) as *const Cell<u8> }.p };
    let c: &Cell<u8> = unsafe { &*hidden };
    let q: &mut u8 = unsafe { &mut *base };
    let _ = peek_first(q, c);
}
