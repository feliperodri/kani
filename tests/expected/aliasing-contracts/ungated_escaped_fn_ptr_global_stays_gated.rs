// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer into a global stored as a function pointer in memory that an erased argument reaches:
//! `transmute` keeps its provenance, and the proof keeps its own stored function pointer (the window
//! is smaller than the pointee). The escape bit sees function pointers stored in memory, so the gate
//! stays closed (GATED). Miri: the write through the loaded pointer disables `s`, and reading `s` is
//! undefined behavior.

static mut Y: u8 = 0;

fn dummy() {}

#[cfg_attr(kani, kani::footprint(rd(pp)))]
unsafe fn f(pp: *const usize) -> u8 {
    let loaded = unsafe { *(pp as *const *mut u8) };
    if loaded == &raw mut Y {
        unsafe { *loaded = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(4)]
fn check_f() {
    let h: fn() = dummy;
    let _ = unsafe { f(&raw const h as *const usize) };
}

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    let h: fn() = unsafe { std::mem::transmute::<*mut u8, fn()>(&raw mut Y) };
    let _ = unsafe { f(&raw const h as *const usize) };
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
