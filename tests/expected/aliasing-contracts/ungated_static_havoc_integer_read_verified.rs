// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! Control: a static source `rd(static N)` of an integer type, which the body only reads. In the
//! ungated mode, the proof's top-level call gives `N` any value, whatever the harness wrote, and
//! the body is right for every value: the proof verifies; the caller is GATED by the driver's
//! record, as the proof's harness is not the generated pointer harness
//! (`ungated_static_integer_verified` has one). Miri: no undefined behavior.

static mut N: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(static N)))]
fn get() -> u8 {
    unsafe { N }.wrapping_add(1)
}

#[cfg(kani)]
#[kani::proof_for_contract(get)]
fn check_get() {
    unsafe { N = 7 };
    let _ = get();
}

fn caller_body() {
    unsafe { N = 3 };
    let _ = get();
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
