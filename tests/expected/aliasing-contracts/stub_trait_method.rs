// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness write_after_peek --cbmc-args --object-bits 12

trait Peek {
    unsafe fn peek(p: *const u8) -> u8;
}

struct S;

impl Peek for S {
    #[kani::footprint(rd(p))]
    #[kani::requires(true)]
    unsafe fn peek(p: *const u8) -> u8 {
        unsafe { *p }
    }
}

#[kani::proof_for_contract(<S as Peek>::peek)]
fn check_peek() {
    let x: u8 = kani::any();
    unsafe { <S as Peek>::peek(&x as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(<S as Peek>::peek)]
fn write_after_peek() {
    let mut x = 0u8;
    let p = &raw mut x;
    let a = unsafe { &mut *p };
    *a = 1;
    let _v = unsafe { <S as Peek>::peek(p) };
    *a = 2;
}
