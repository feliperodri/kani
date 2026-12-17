// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `fail_unknown_ref_entry_retag` with the slice's tag known: the instance whose entry retag of the
//! empty slice fills `W` at the byte `q` covers sees the body's read through `q` make that
//! protected node conflicted, which the empty footprint does not: the end check fails.

#[kani::footprint()]
fn peek_first(q: &mut u8, _rest: &mut [u8]) -> u8 {
    *q
}

#[kani::proof_for_contract(peek_first)]
fn check_peek_first() {
    let mut a: [u8; 2] = kani::any();
    let base = &raw mut a as *mut u8;
    let rest = base.wrapping_add(1);
    let p: &mut [u8] = unsafe { core::slice::from_raw_parts_mut(rest, 0) };
    let q: &mut u8 = unsafe { &mut *base };
    let _ = peek_first(q, p);
}
