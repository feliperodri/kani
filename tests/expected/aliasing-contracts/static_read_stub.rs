// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! The call reads the static, which freezes the caller's Active reference into it; the next write
//! through it is undefined behavior. The stub's read through the root reports it (without a
//! footprint, the replaced call fails as unsupported).

static mut X: u8 = 0;

#[kani::footprint(rd(static X))]
#[kani::ensures(|_: &u8| true)]
fn get() -> u8 {
    unsafe { X }
}

#[kani::proof_for_contract(get)]
fn check_get() {
    get();
}

#[kani::proof]
#[kani::stub_verified(get)]
fn caller() {
    let a = unsafe { &mut *core::ptr::addr_of_mut!(X) };
    *a = 1;
    let _v = get();
    *a = 2;
}
