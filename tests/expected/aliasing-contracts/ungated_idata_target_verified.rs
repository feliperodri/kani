// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The initial data of the static `T` points into the static `Z`, and the caller reads that
//! pointer into a local after the stub's call: no pointer is stored in memory, copied, or passed
//! to the stub, so no site sets the escape bit, and the caller verifies. Miri: no undefined
//! behavior.

static mut Y: u8 = 0;
static mut Z: u8 = 0;

struct P(*mut u8);
unsafe impl Sync for P {}

// Initial data that points into `Z`, which the caller reads after the stub's call into a local.
static T: P = P(&raw mut Z);

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn f(p: *const u8) -> u8 {
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let b: u8 = kani::any();
    let _ = unsafe { f(&raw const b) };
}

fn caller_body() {
    let x = 3u8;
    let s: &u8 = &x;
    let _ = unsafe { f(&raw const x) };
    let _v = *s;
    let _p: *mut u8 = T.0;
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
