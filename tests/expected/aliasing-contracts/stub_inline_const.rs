// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness write_after_peek --cbmc-args --object-bits 12

//! The body reads through a closure defined in an inline const: a direct call, which the proof
//! runs; the stub reads `p` and freezes the caller's Active `a`.

#[kani::footprint(rd(p))]
#[kani::requires(true)]
unsafe fn peek_const(p: *const u8) -> u8 {
    let read = const { |q: *const u8| unsafe { *q } };
    read(p)
}

#[kani::proof_for_contract(peek_const)]
fn check_peek_const() {
    let x: u8 = kani::any();
    unsafe { peek_const(&x as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(peek_const)]
fn write_after_peek() {
    let mut x = 0u8;
    let p = &raw mut x;
    let a = unsafe { &mut *p };
    *a = 1;
    let _v = unsafe { peek_const(p) };
    *a = 2;
}
