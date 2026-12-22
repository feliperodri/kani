// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer into a global stored in memory that an argument reaches, under a type that holds no
//! pointer: `pp: *const usize` points to a local that holds a pointer into the static `Y`, and no
//! pointer of the call points into `Y`. The window is smaller than `pp`'s pointee, so the proof
//! runs with the harness's own stored pointer only, which never points into `Y`, and the body
//! writes `Y` only where the loaded pointer is `Y`'s address. The escape bit keeps the gate closed
//! (GATED) although no pointer of the call points into `Y`. Miri: the write through the loaded
//! pointer disables `s`, and reading `s` is undefined behavior.

static mut Y: u8 = 0;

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

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    let cell: *mut u8 = &raw mut Y;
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
