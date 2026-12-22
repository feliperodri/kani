// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The cost of the escape bit at copies stays with globals whose initial data holds pointers: bytes
//! copied out of a static whose initial data holds none set no bit, and the stub's call verifies.
//! Miri: no undefined behavior.

static TABLE: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 8];

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn f(p: *const u8) -> u8 {
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let a: u8 = kani::any();
    let _ = unsafe { f(&raw const a) };
}

fn caller_body() {
    let x = 7u8;
    let mut copy = [0u8; 8];
    unsafe { core::ptr::copy_nonoverlapping(TABLE.as_ptr(), copy.as_mut_ptr(), 8) };
    let _ = unsafe { f(&raw const x) };
    assert!(copy[7] == 8);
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
