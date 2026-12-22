// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer copied out of a static's initial data into bytes whose type holds no pointer: the
//! caller copies the pointer that the static `P` holds (into the global `Y`) into a
//! `[MaybeUninit<u8>; 8]`, and the body loads it back and writes `Y` through it, beyond its
//! footprint. No pointer of the call points into `Y` (`q` points into the caller's array, and the
//! pointer in it is hidden from the count). The window covers the array, so the proof's runs load
//! every value there, `Y`'s address included, through a pointer whose tag is unknown: the proof
//! fails, and the stub's call stays GATED; the copy sets the escape bit too
//! (`ungated_escaped_global_copied_stays_gated` has a proof that verifies). Miri: the write
//! disables `s`, and reading `s` is undefined behavior.

use std::mem::MaybeUninit;

static mut Y: u8 = 0;
static mut P: *mut u8 = &raw mut Y;

#[cfg_attr(kani, kani::footprint(rd(q)))]
unsafe fn f(q: &[MaybeUninit<u8>; 8]) -> u8 {
    let loaded: *mut u8 = unsafe { core::ptr::read_unaligned(q.as_ptr() as *const *mut u8) };
    if loaded == &raw mut Y {
        unsafe { *loaded = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(8)]
fn check_f() {
    let q: [MaybeUninit<u8>; 8] = unsafe { core::mem::transmute(kani::any::<[u8; 8]>()) };
    let _ = unsafe { f(&q) };
}

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    let mut q = [MaybeUninit::<u8>::uninit(); 8];
    unsafe {
        core::ptr::copy_nonoverlapping(&raw const P as *const u8, q.as_mut_ptr() as *mut u8, 8)
    };
    let _ = unsafe { f(&q) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
