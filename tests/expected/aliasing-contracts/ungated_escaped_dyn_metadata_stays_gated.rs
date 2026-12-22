// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer into the global `Y` stored as the metadata of a `dyn` pointer, in memory that an erased
//! argument reaches: the escape bit checks a `dyn` pointer's metadata word too (GATED). Miri: the
//! metadata is no vtable, which is undefined behavior.

static mut Y: u8 = 0;

trait Tr {}
impl Tr for u8 {}

#[cfg_attr(kani, kani::footprint(rd(pp)))]
unsafe fn f(pp: *const [usize; 2]) -> u8 {
    let loaded = unsafe { *(pp as *const *mut u8).add(1) };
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
    let w: *const dyn Tr = &raw const b;
    let _ = unsafe { f(&raw const w as *const [usize; 2]) };
}

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    let parts: (*const u8, *mut u8) = (core::ptr::null(), &raw mut Y);
    let w = unsafe { std::mem::transmute::<(*const u8, *mut u8), *const dyn Tr>(parts) };
    let _ = unsafe { f(&raw const w as *const [usize; 2]) };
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
