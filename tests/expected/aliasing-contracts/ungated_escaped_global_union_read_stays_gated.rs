// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `ungated_escaped_global_copied_stays_gated`, with the pointer read out of the initial data
//! of the static `P` as a `MaybeUninit<u64>`, whose copy keeps the bytes of the union, pointer
//! included. The read of a value that holds a union, behind a pointer into a global whose initial
//! data points into the tracked object, sets the escape bit (GATED). Miri: the write through the
//! loaded pointer disables `s`, and reading `s` is undefined behavior.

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
    let cell: core::mem::MaybeUninit<u64> =
        unsafe { *(&raw const P as *const core::mem::MaybeUninit<u64>) };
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
