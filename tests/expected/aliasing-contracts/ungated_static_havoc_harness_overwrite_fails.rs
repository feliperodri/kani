// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A static source `rd(static P)` whose initial data points to `Y`; the body writes `Y` through `P`
//! where it is `Y`'s, and the proof's harness overwrites `P` before the call. At the caller `P` still
//! holds its initial pointer. In the ungated mode, the proof's top-level call gives every writable
//! static any value, whatever the harness wrote, so the proof sees the body's write and fails; the
//! caller is GATED, as the proof did not verify. Miri: the write disables the caller's shared
//! reference to `Y`; the stub only reads `P`.

static mut Y: u8 = 0;
static mut P: *mut u8 = &raw mut Y;

#[cfg_attr(kani, kani::footprint(rd(static P)))]
fn get() -> u8 {
    let q = unsafe { P };
    if q == &raw mut Y {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(get)]
fn check_get() {
    let mut b: u8 = kani::any();
    let _ = &mut b;
    unsafe { P = &raw mut b };
    let _ = get();
}

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    let _ = get();
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(get)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
