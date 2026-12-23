// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The address of a kept pointer reaches its field through the result's `Deref`, which the proof
//! evaluates after the body, before its check of the keeps: there, `kani::assume` drops the
//! executions in which the body returns a pointer with less permission than the footprint keeps
//! (a shared reborrow for `keep_mut(p)`). The proof fails as unsupported (Miri: UB in `main`, which
//! writes through the kept pointer as the footprint allows).

use std::ops::Deref;

pub struct Inner {
    pub r: *mut u8,
}

pub struct R {
    inner: Inner,
    shared: bool,
}

impl Deref for R {
    type Target = Inner;
    fn deref(&self) -> &Inner {
        #[cfg(kani)]
        kani::assume(!self.shared);
        &self.inner
    }
}

#[cfg_attr(kani, kani::footprint(rd(p), returns(ret.r = keep_mut(p))))]
unsafe fn f(p: *mut u8) -> R {
    let shared = unsafe { *p } != 0;
    let r = if shared {
        let s: &u8 = unsafe { &*p };
        s as *const u8 as *mut u8
    } else {
        let m: &mut u8 = unsafe { &mut *p };
        m as *mut u8
    };
    R { inner: Inner { r }, shared }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw mut a) };
}

fn main() {
    let mut a = 5u8;
    let res = unsafe { f(&raw mut a) };
    unsafe { *res.inner.r = 1 };
}
