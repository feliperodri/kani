// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness freezes --cbmc-args --object-bits 12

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
fn freezes() {
    let mut x = 0u8;
    let p = &raw mut x;
    let a = unsafe { &mut *p };
    *a = 1;
    let _v = unsafe { peek_g::<u8>(p) };
    *a = 2;
}
