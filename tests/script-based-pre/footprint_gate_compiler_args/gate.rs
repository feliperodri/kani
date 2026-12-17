// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A footprint whose proof verifies, and a caller that relies on its stub, at a placement the
//! proof covers (one pointer, in an allocation of its own). The caller is GATED: no mode lifts the
//! gate in this version.

#[kani::footprint(rd(p))]
unsafe fn read(p: *const u8) -> u8 {
    unsafe { *p }
}

#[kani::proof_for_contract(read)]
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
