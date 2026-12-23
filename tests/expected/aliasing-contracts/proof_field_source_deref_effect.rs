// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A field source whose `Deref` writes memory fails the footprint's proof as unsupported: the
//! proof computes the holder of `w.r` before the body, through `W::deref`, which sets the static
//! `C`, and which the program, which never evaluates the footprint, never calls (Miri: no UB).

use std::ops::Deref;

static mut C: u8 = 0;

struct H {
    r: *const u8,
}

struct W {
    h: H,
}

impl Deref for W {
    type Target = H;
    fn deref(&self) -> &H {
        unsafe { C = 1 };
        &self.h
    }
}

#[cfg_attr(kani, kani::footprint(rd(w.r)))]
unsafe fn f(w: W) -> u8 {
    unsafe { *w.h.r }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
fn check_f() {
    let b: u8 = kani::any();
    let _ = unsafe { f(W { h: H { r: &raw const b } }) };
}

fn main() {
    let b = 7u8;
    let _ = unsafe { f(W { h: H { r: &raw const b } }) };
    assert_eq!(unsafe { C }, 0);
}
