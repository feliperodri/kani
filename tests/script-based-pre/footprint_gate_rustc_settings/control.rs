// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A footprint whose generated proof verifies, and a caller that relies on its stub, at a
//! placement the proof covers: in the ungated mode the caller verifies (`check.sh`).

#![allow(unused)]
#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn read(p: *const u8) -> u8 {
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(read)]
#[kani::pointer_harness(1)]
fn check_read() {
    let a: u8 = kani::any();
    unsafe { read(&a) };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(read)]
fn caller() {
    let a: u8 = 1;
    let _ = unsafe { read(&a) };
}

fn main() {
    let a = 1u8;
    let _ = unsafe { read(&a) };
}
