// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A static source out of the gate: `wr(static G)`. The stub replays the write through the
//! static's root, which invalidates the caller's reference into `G`: Kani reports the caller's
//! later write through it. Miri: the write through `r` after the call is undefined behavior.

static mut G: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(p), wr(static G)))]
#[cfg_attr(kani, kani::modifies(&raw mut G))]
unsafe fn set_g(p: *mut u8) -> u8 {
    unsafe { G = 1 };
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(set_g)]
#[kani::pointer_harness(1)]
fn check_set_g() {
    let mut a: u8 = kani::any();
    let _ = unsafe { set_g(&raw mut a) };
}

fn caller_body() {
    let r = unsafe { &mut *(&raw mut G) };
    *r = 5;
    let mut x = 0u8;
    let _ = unsafe { set_g(&raw mut x) };
    *r = 6;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(set_g)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
