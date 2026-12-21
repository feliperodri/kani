// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The stub soundness proof's counterexample: the harness passes `peek_first` an empty slice whose
//! tag the aliasing checks do not know (read back from a union whose two fields have bytes, in
//! which they follow no pointer), next to the byte `q` reads. In the instances Kani runs, the slice's protected entry retag fills no slot, and the
//! empty footprint would pass; where the tag is known (`fail_known_ref_entry_retag`), the retag can
//! fill `W` at that byte, and the end check fails. The retag fails as undecided.

#[kani::footprint()]
fn peek_first(q: &mut u8, _rest: &mut [u8]) -> u8 {
    *q
}

/// A union whose two fields have bytes: the checks track no pointer in it.
union Hide {
    p: *mut u8,
    _n: usize,
}

#[kani::proof_for_contract(peek_first)]
fn check_peek_first() {
    let mut a: [u8; 2] = kani::any();
    let base = &raw mut a as *mut u8;
    let rest = unsafe { Hide { p: base.wrapping_add(1) }.p };
    let p: &mut [u8] = unsafe { core::slice::from_raw_parts_mut(rest, 0) };
    let q: &mut u8 = unsafe { &mut *base };
    let _ = peek_first(q, p);
}
