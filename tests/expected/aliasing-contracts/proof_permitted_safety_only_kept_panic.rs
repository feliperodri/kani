// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --prove-safety-only --cbmc-args --object-bits 12

//! As `proof_permitted_safety_only_condition_panic`, for the address of a kept pointer: the result's
//! `Deref` overflows where the body keeps a shared reborrow for `keep_mut(p)`, which would drop
//! those executions before the check of the keeps. The proof fails as unsupported (Miri: UB in
//! `main`).

#![allow(unused, arithmetic_overflow)]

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
        let _ = (self.shared as u8) + 255;
        &self.inner
    }
}

#[cfg_attr(kani, kani::footprint(rd(p), returns(ret.r = keep_mut(p))))]
#[cfg_attr(kani, kani::panics_if(false))]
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
