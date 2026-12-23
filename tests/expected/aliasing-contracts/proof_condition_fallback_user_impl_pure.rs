// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint condition that calls `disjoint_bitor` on a type of the user's whose impl of
//! `DisjointBitOr` only computes a value: the walk of the clauses follows the intrinsic's fallback
//! body into the impl, finds no effect, and the proof verifies (Miri: no UB in `main`).

#![feature(core_intrinsics, core_intrinsics_fallbacks)]
#![allow(unused, internal_features)]

use std::intrinsics::fallback::DisjointBitOr;

#[derive(Clone, Copy)]
struct W(u8);

impl DisjointBitOr for W {
    unsafe fn disjoint_bitor(self, other: Self) -> Self {
        W(self.0 | other.0)
    }
}

#[cfg_attr(kani, kani::footprint(if { let v: u8 = unsafe { *p }; let _ = unsafe { core::intrinsics::disjoint_bitor(W(v), W(0)) }; true } { wr(p), wr(q) } else { wr(p), wr(q) }))]
#[cfg_attr(kani, kani::modifies(q))]
unsafe fn f(p: *mut u8, q: *mut u8) {
    if unsafe { *p } != 0 {
        unsafe { *q = 1 };
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { f(&raw mut a, &raw mut b) };
}

fn main() {
    let mut a = 5u8;
    let mut b = 0u8;
    unsafe { f(&raw mut a, &raw mut b) };
}
