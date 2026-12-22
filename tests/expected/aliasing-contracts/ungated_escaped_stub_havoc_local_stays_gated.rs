// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A local tracked object and no global: `put` stores its argument into the caller's word, `get` loads
//! it and writes where it equals its own argument. The havoc of `put`'s target keeps the escape bit
//! set (GATED); with both bodies, the aliasing checks find the undefined behavior. Miri: undefined
//! behavior.

#[cfg_attr(kani, kani::footprint(wr(slot)))]
#[cfg_attr(kani, kani::modifies(slot))]
unsafe fn put(slot: *mut usize, p: *mut u8) {
    unsafe { *(slot as *mut *mut u8) = p };
}

#[cfg(kani)]
#[kani::proof_for_contract(put)]
#[kani::pointer_harness(8)]
fn check_put() {
    let mut w: usize = kani::any();
    let mut b: u8 = kani::any();
    unsafe { put(&raw mut w, &raw mut b) };
}

#[cfg_attr(kani, kani::footprint(rd(pp)))]
unsafe fn get(pp: *const usize, q: *mut u8) -> u8 {
    let loaded = unsafe { *(pp as *const *mut u8) };
    if loaded == q {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(get)]
#[kani::pointer_harness(4)]
fn check_get() {
    let mut b: u8 = kani::any();
    let cell: *mut u8 = &raw mut b;
    let mut d: u8 = kani::any();
    let _ = unsafe { get(&raw const cell as *const usize, &raw mut d) };
}

fn caller_body() {
    let mut x: u8 = 0;
    let p: *mut u8 = &raw mut x;
    let s: &u8 = unsafe { &*p };
    let mut cell: usize = 0;
    unsafe { put(&raw mut cell, p) };
    let _ = unsafe { get(&raw const cell, p) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(put)]
#[kani::stub_verified(get)]
fn caller() {
    caller_body()
}

// Both bodies run: the checks report the undefined behavior.
#[cfg(kani)]
#[kani::proof]
fn caller_plain() {
    caller_body()
}

fn main() {
    caller_body()
}
