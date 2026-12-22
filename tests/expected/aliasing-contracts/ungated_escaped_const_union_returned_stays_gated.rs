// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A constant of union type whose value points into the global `Y`, returned by a function and
//! stored as the call's destination, in memory that an erased argument reaches. The read of the
//! constant, and the store of the returned union value, set the escape bit (GATED). Miri: the write
//! disables `s`, and reading `s` is undefined behavior.

static mut Y: u8 = 0;

#[derive(Clone, Copy)]
union U {
    p: *mut u8,
    w: usize,
}

const CU: U = U { p: &raw mut Y };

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

#[inline(never)]
fn get() -> U {
    CU
}

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    let cell: U = get();
    let _ = unsafe { f(&raw const cell as *const usize) };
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
