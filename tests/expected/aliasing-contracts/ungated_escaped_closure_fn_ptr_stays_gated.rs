// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer into the global `Y` captured, as a function pointer, by a closure stored in memory that
//! an erased argument reaches: the escape bit sees the closure's captures (GATED). Miri: the
//! write disables `s`, and reading `s` is undefined behavior.

static mut Y: u8 = 0;

fn dummy() {}

#[cfg_attr(kani, kani::footprint(rd(pp)))]
unsafe fn f(pp: *const usize) -> u8 {
    let loaded = unsafe { *(pp as *const *mut u8).add(0) };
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
    let c = move || h();
    let _ = unsafe { f(&raw const c as *const usize) };
}

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    let h: fn() = unsafe { std::mem::transmute::<*mut u8, fn()>(&raw mut Y) };
    let c = move || {
        let _ = h;
    };
    let _ = unsafe { f(&raw const c as *const usize) };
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
