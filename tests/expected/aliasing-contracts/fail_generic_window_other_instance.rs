// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness aliased_u16 --cbmc-args --object-bits 12

//! A stub whose footprint writes memory that two unprotected arguments reach fails closed, unless a
//! generated pointer harness proves its instantiation: the one of `u8` does not cover `u16`, whose
//! body differs, so the aliased call of the `u16` stub fails closed.

#[kani::footprint(wr(a), wr(b))]
#[kani::modifies(a, b)]
unsafe fn store_both<T: Copy>(a: *mut T, b: *mut T, v: T) {
    if core::mem::size_of::<T>() == 2 {
        let r = unsafe { &mut *a };
        unsafe { *b = v };
        *r = v;
    } else {
        unsafe { *a = v };
        unsafe { *b = v };
    }
}

#[kani::proof_for_contract(store_both)]
#[kani::pointer_harness(4)]
fn check_u8() {
    let mut x: u8 = kani::any();
    let mut y: u8 = kani::any();
    unsafe { store_both::<u8>(&raw mut x, &raw mut y, 1) };
}

#[kani::proof_for_contract(store_both)]
fn check_u16() {
    let mut x: u16 = kani::any();
    let mut y: u16 = kani::any();
    unsafe { store_both::<u16>(&raw mut x, &raw mut y, 1) };
}

#[kani::proof]
#[kani::stub_verified(store_both)]
fn aliased_u16() {
    let mut x = 0u16;
    let p = &raw mut x;
    unsafe { store_both::<u16>(p, p, 1) };
}
