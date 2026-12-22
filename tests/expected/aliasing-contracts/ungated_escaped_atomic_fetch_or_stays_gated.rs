// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer slot that starts null and gets the bits of `x`'s address through
//! `AtomicPtr::fetch_or`, which no store of a pointer with provenance does: a read-modify-write of
//! a pointer counts as an unknown store for the escape bit, and the stub stays GATED. Miri: the
//! body's write through the pointer without provenance is undefined behavior.

#![allow(unused, static_mut_refs)]
use std::ptr::{self, NonNull};
use std::sync::atomic::{AtomicPtr, Ordering::SeqCst};

#[cfg_attr(kani, kani::footprint(rd(pp), rd(q)))]
unsafe fn f(pp: *const usize, q: *mut u8) -> u8 {
    let loaded = unsafe { *(pp as *const *mut u8) };
    if loaded == q {
        unsafe { *loaded = 9 };
    }
    unsafe { *q }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(4)]
fn check_f() {
    let b: u8 = kani::any();
    let cell: *const u8 = &raw const b;
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw const cell as *const usize, &raw mut a) };
}

fn caller_body(_c: bool) {
    let mut x: u8 = 0;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let a: AtomicPtr<u8> = AtomicPtr::new(ptr::null_mut());
    let _ = a.fetch_or(px.addr(), SeqCst);
    let _ = unsafe { f(a.as_ptr() as *const usize, px) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body(kani::any())
}

fn main() {
    caller_body(false)
}
