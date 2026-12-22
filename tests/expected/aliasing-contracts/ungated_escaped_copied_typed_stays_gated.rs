// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of `ungated_escaped_copied_initial_data_stays_gated`: the pointer that the static
//! `P` holds is copied into a typed `*mut u8` local, which the placement check counts as a
//! pointer stored behind the argument (one level down), and it points into the global `Y`: the
//! gate's check of globals keeps the gate closed, and so does the escape bit, which the typed
//! copy sets. Miri: the write disables `s`, and reading `s` is undefined behavior.

static mut Y: u8 = 0;
static mut P: *mut u8 = &raw mut Y;

#[cfg_attr(kani, kani::footprint(rd(h)))]
unsafe fn f(h: &*mut u8) -> u8 {
    let loaded: *mut u8 = *h;
    if loaded == &raw mut Y {
        unsafe { *loaded = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(8)]
fn check_f() {
    let b: u8 = kani::any();
    let cell: *mut u8 = &raw const b as *mut u8;
    let _ = unsafe { f(&cell) };
}

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    let mut cell: *mut u8 = core::ptr::null_mut();
    unsafe { core::ptr::copy_nonoverlapping(&raw const P, &raw mut cell, 1) };
    let _ = unsafe { f(&cell) };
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
