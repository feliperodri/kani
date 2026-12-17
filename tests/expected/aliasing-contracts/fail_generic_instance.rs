// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness use_unproved_instance --cbmc-args --object-bits 12

//! A stub of an instantiation that no harness proves fails closed: the proof covers only `u8`.

#[kani::footprint(rd(p))]
#[kani::requires(true)]
unsafe fn peek_g<T: Copy>(p: *const T) -> T {
    unsafe { *p }
}

#[kani::proof_for_contract(peek_g)]
fn check_peek_u8() {
    let x: u8 = kani::any();
    unsafe { peek_g::<u8>(&x as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(peek_g)]
fn use_unproved_instance() {
    let x = 1u16;
    let _ = unsafe { peek_g::<u16>(&x as *const u16) };
}
