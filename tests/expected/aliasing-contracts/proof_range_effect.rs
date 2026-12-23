// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A range bound that writes memory fails the footprint's proof as unsupported, as a condition
//! does (`proof_condition_effect`): `len(p)` sets `*p` to 0 before the body, which would then
//! never reach its undefined behavior (Miri: UB in `main`, where `*p` is 5).

unsafe fn len(p: *mut u8) -> usize {
    unsafe { *p = 0 };
    1
}

#[cfg_attr(kani, kani::footprint(wr(p.bytes[0..len(p)]), wr(q)))]
#[cfg_attr(kani, kani::modifies(q))]
unsafe fn f(p: *mut u8, q: *mut u8) {
    if unsafe { *p } != 0 {
        let x = unsafe { &mut *q };
        unsafe { *q = 1 };
        *x = 2;
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { f(&raw mut a, &raw mut b) };
}

fn main() {
    let mut a = 5u8;
    let mut b = 0u8;
    unsafe { f(&raw mut a, &raw mut b) };
}
