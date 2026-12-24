// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A footprint whose generated proof verifies, and a caller that relies on its stub, at a
//! placement the proof covers (one pointer, in an allocation of its own). In the ungated mode the
//! caller verifies unless the compiler ran with a Kani compiler option that Kani did not pass
//! itself (`../check.sh`).

#[kani::footprint(rd(p))]
unsafe fn read(p: *const u8) -> u8 {
    unsafe { *p }
}

#[kani::proof_for_contract(read)]
#[kani::pointer_harness(1)]
fn check_read() {
    let a: u8 = kani::any();
    unsafe { read(&a) };
}

#[kani::proof]
#[kani::stub_verified(read)]
fn caller() {
    let a: u8 = 1;
    let _ = unsafe { read(&a) };
}
