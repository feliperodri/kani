// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The control of `proof_kept_deref_effect`: the same `Deref` without the assumption. The check of
//! the keeps runs where the body returns a shared reborrow, and reports that the kept pointer does
//! not have the permission its footprint declares (Miri: UB in `main`).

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
        let _ = self.shared;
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
