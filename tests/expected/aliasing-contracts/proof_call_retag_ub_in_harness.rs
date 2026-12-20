// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The entry retag of the proof's call reads through a reference that the harness disabled:
//! undefined behavior in the harness's state, which the proof used to assume away with the entry
//! retags. Now checked in the harness's own execution. The harness's reborrow of the argument at
//! the call reports it first; the proof's own check of the same retag comes after that report on
//! every run, so it reports nothing (no report after a run's first).

#[kani::footprint(rd(r))]
fn peek_ref(r: &u8) -> u8 {
    *r
}

#[kani::proof_for_contract(peek_ref)]
fn check_peek_ref() {
    let mut x: u8 = 0;
    let first = &mut x;
    let shared = unsafe { &*(first as *const u8) };
    let second = &mut x;
    *second = 5;
    let _ = peek_ref(shared);
}
