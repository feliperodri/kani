// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `ungated_escaped_global_erased_stays_gated`, with the pointer copied as bytes out of the
//! initial data of the static `P` (into `Y`) into a `u64` that `pp` points to: no typed store
//! writes the pointer, and the copy makes a location that holds a pointer into `Y` and is not
//! initial data. The copy of a global whose initial data points into the tracked object sets the
//! escape bit, which keeps the gate closed (GATED). Miri: the write through the loaded pointer
//! disables `s`, and reading `s` is undefined behavior.

static mut Y: u8 = 0;
static mut P: *mut u8 = &raw mut Y;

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
    let mut cell: u64 = 0;
    unsafe {
        core::ptr::copy_nonoverlapping(&raw const P as *const u8, &raw mut cell as *mut u8, 8)
    };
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
