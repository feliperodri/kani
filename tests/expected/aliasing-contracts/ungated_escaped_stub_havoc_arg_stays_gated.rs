// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A footprint stub's havoc of a `modifies` target stands for whatever the function stored there: `g`
//! stores its pointer argument into a `usize` target, and `f` loads it. `g`'s call has a pointer into
//! the tracked object and its havoc can hold a pointer, so its return keeps the escape bit set, and
//! `f`'s gate stays closed (GATED). Miri: the write disables `s`, and reading `s` is undefined
//! behavior.

#[cfg_attr(kani, kani::footprint(wr(slot)))]
#[cfg_attr(kani, kani::modifies(slot))]
unsafe fn g(slot: *mut usize, x: *mut u8) {
    unsafe { *(slot as *mut *mut u8) = x };
}

#[cfg_attr(kani, kani::footprint(rd(pp), rd(q)))]
unsafe fn f(pp: *const usize, q: *mut u8) -> u8 {
    let loaded = unsafe { *(pp as *const *mut u8) };
    if loaded == q {
        unsafe { *loaded = 9 };
    }
    unsafe { *q }
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let mut w: usize = kani::any();
    let mut a: u8 = kani::any();
    unsafe { g(&raw mut w, &raw mut a) };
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

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let mut slot: usize = 0;
    unsafe { g(&raw mut slot, px) };
    let _ = unsafe { f(&raw const slot, px) };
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
