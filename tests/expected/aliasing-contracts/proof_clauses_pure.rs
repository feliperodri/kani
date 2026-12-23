// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Conditions, ranges and field sources whose code calls functions that only read do not fail the
//! proof: `is_set` reads through its argument, `len` reads a field, and the source `w.r` reaches
//! its field through a user `Deref`. The footprint holds, and the proof verifies (Miri: no UB).

use std::ops::Deref;

struct H {
    r: *const u8,
    n: usize,
}

struct W {
    h: H,
}

impl Deref for W {
    type Target = H;
    fn deref(&self) -> &H {
        &self.h
    }
}

unsafe fn is_set(p: *const u8) -> bool {
    unsafe { *p != 0 }
}

fn len(h: &H) -> usize {
    h.n
}

#[cfg_attr(kani, kani::footprint(rd(p), if is_set(p) { wr(p.bytes[0..len(&w.h)]) }, rd(w.r)))]
#[cfg_attr(kani, kani::modifies(p))]
unsafe fn f(p: *mut u8, w: W) {
    if unsafe { *p } != 0 && w.h.n == 1 {
        unsafe { *p = unsafe { *w.h.r } };
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let n: usize = if kani::any() { 1 } else { 0 };
    unsafe { f(&raw mut a, W { h: H { r: &raw const b, n } }) };
}

fn main() {
    let mut a = 5u8;
    let b = 7u8;
    unsafe { f(&raw mut a, W { h: H { r: &raw const b, n: 1 } }) };
}
