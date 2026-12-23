// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A `frees` item that names a source that is not a `Box`, in a branch the proof never takes: the
//! proof still evaluates the item's target, through the source's `Deref`, which sets `*p` to 0
//! before the body. The proof fails as unsupported (Miri: UB in `main`).

use std::ops::Deref;

static ZERO: u8 = 0;

struct W {
    p: *mut u8,
}

impl Deref for W {
    type Target = u8;
    fn deref(&self) -> &u8 {
        unsafe { *self.p = 0 };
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
