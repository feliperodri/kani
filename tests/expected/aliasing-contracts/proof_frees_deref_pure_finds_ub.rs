// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The control of `proof_frees_deref_effect`: the same `Deref` without the write. The walk of the
//! footprint's clauses finds no effect, and the proof reports the body's undefined behavior (Miri:
//! UB in `main`).

use std::ops::Deref;

static ZERO: u8 = 0;

struct W {
    p: *mut u8,
}

impl Deref for W {
    type Target = u8;
    fn deref(&self) -> &u8 {
        let _ = self.p;
        &ZERO
    }
}

#[cfg_attr(kani, kani::footprint(if false { frees(w) } else { wr(p), wr(q) }))]
#[cfg_attr(kani, kani::modifies(q))]
unsafe fn f(w: W, p: *mut u8, q: *mut u8) {
    let _ = w;
    if unsafe { *p } != 0 {
        let x = unsafe { &mut *q };
        unsafe { *q = 1 };
        *x = 2;
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    let pa = &raw mut a;
    unsafe { f(W { p: pa }, pa, &raw mut b) };
}

fn main() {
    let mut a = 5u8;
    let mut b = 0u8;
    let pa = &raw mut a;
    unsafe { f(W { p: pa }, pa, &raw mut b) };
}
