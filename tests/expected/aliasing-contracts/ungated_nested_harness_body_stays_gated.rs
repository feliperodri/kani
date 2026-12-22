// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of the nested harness: the same calls with the inner harness's body called directly;
//! the escape bit sees the stored pointer (GATED), and the real bodies report the undefined
//! behavior. Miri: undefined behavior.

static mut Y: u8 = 0;
static mut CELLP: *const usize = std::ptr::null();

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
    let b: u8 = kani::any();
    let cell: *const u8 = &raw const b;
    let _ = unsafe { f(&raw const cell as *const usize) };
}

fn inner_body() {
    let p = unsafe { CELLP };
    if !p.is_null() {
        let s: &u8 = unsafe { &*(&raw const Y) };
        let _ = unsafe { f(p) };
        let _v = *s;
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn inner() {
    inner_body()
}

fn run_inner() {
    inner_body();
}

fn outer_body() {
    let cell: *mut u8 = &raw mut Y;
    unsafe { CELLP = &raw const cell as *const usize };
    run_inner();
    unsafe { CELLP = std::ptr::null() };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn outer() {
    outer_body()
}

#[cfg(kani)]
#[kani::proof]
fn outer_plain() {
    outer_body()
}

fn main() {
    outer_body()
}
