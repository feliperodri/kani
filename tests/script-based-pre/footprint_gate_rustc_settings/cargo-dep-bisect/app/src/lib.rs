// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A footprint function that calls a function of a path dependency (`../dep`), which reads a
//! `u32` through a misaligned pointer (Miri: UB).

#[kani::footprint(rd(p))]
unsafe fn read(p: *const u8) -> u8 {
    unsafe { *p }.wrapping_add(dep::misaligned())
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
