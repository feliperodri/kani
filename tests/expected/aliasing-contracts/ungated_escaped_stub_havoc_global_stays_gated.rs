// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `ungated_escaped_stub_havoc_arg_stays_gated`, with `g` storing the address of the global `Y`,
//! which it names: a global is an object any function may name (GATED). Miri: the write disables
//! `s`, and reading `s` is undefined behavior.

static mut Y: u8 = 0;

#[cfg_attr(kani, kani::footprint(wr(slot)))]
#[cfg_attr(kani, kani::modifies(slot))]
unsafe fn g(slot: *mut usize) {
    unsafe { *(slot as *mut *mut u8) = &raw mut Y };
}

#[cfg_attr(kani, kani::footprint(rd(pp)))]
unsafe fn f(pp: *const usize) -> u8 {
    let loaded = unsafe { *(pp as *const *mut u8) };
    if loaded == &raw mut Y {
        unsafe { *loaded = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let mut w: usize = kani::any();
    unsafe { g(&raw mut w) };
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(4)]
fn check_f() {
    let b: u8 = kani::any();
    let cell: *const u8 = &raw const b;
    let _ = unsafe { f(&raw const cell as *const usize) };
}

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    let mut slot: usize = 0;
    unsafe { g(&raw mut slot) };
    let _ = unsafe { f(&raw const slot) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(g)]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
