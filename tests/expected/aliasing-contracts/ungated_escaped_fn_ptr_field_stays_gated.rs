// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer into the global `Y` stored as the function pointer field of a struct, after a byte,
//! in memory that an erased argument reaches (GATED). Miri: the write disables `s`, and reading
//! `s` is undefined behavior.

static mut Y: u8 = 0;

fn dummy() {}

#[repr(C)]
struct S {
    tag: u8,
    h: fn(),
}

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
    let v = S { tag: 1, h: dummy };
    let _ = unsafe { f(&raw const v as *const [usize; 2]) };
}

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    let v = S { tag: 1, h: unsafe { std::mem::transmute::<*mut u8, fn()>(&raw mut Y) } };
    let _ = unsafe { f(&raw const v as *const [usize; 2]) };
    let _v = *s;
    let _ = v.tag;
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
