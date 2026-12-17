// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A range's bound borrows a temporary (`&D as *const D as usize`). The stub binds the bound's
//! value with a `let` in its checks, where the borrow, an extending expression, made the temporary
//! live to the end of the clause's block: `D`'s drop, which calls the stubbed footprint function
//! `id`, ran after specification mode ended, inside `f`'s checks. Now the value passes through a
//! call, and the drop runs in specification mode, where `id`'s stub records nothing. So the
//! caller, whose `p` and `w.r` point into one allocation, not separate ones, is GATED, as it is
//! without `id`'s stub; before, the re-entry guard failed it closed. Its read through `s` is
//! undefined behavior (Miri: UB, "read access ... is forbidden"), which `f`'s stub misses. Without
//! the guard, `id`'s stub set the coverage of its own call inside `f`'s checks, and the code for
//! lifting the gate, which this version does not do, passed `f`'s gate: VERIFIED. `D` is
//! zero-sized, so that the proof's checks do not fail on its drop (see `range_temporary_proof.rs`).
//! Both proofs are generated pointer harnesses, which lifting the gate needs.

#[kani::footprint()]
fn id(b: bool) -> bool {
    b
}

#[kani::proof_for_contract(id)]
#[kani::pointer_harness(1)]
fn check_id() {
    let _ = id(kani::any());
}

struct D;

impl Drop for D {
    fn drop(&mut self) {
        let _ = id(true);
    }
}

struct W {
    r: *const u8,
}

// The range is empty: its start is past its end.
#[kani::footprint(rd(p), rd(w.r), rd(p[(&D as *const D as usize)..0]))]
#[kani::modifies(p)]
unsafe fn f(p: *mut u8, w: W) {
    if p as *const u8 == w.r {
        unsafe { *p = 9 };
    }
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { f(&raw mut a, W { r: &raw const b }) };
}

#[kani::proof]
#[kani::stub_verified(f)]
#[kani::stub_verified(id)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    unsafe { f(px, W { r: px }) };
    let _v = *s;
}
