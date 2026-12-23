// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A bound of a keep's `where` clause that writes memory fails the footprint's proof as
//! unsupported: `hi()` sets the static `C`, which the program, which never evaluates the clause,
//! never does (Miri: no UB).

static mut C: u8 = 0;

fn hi() -> usize {
    unsafe { C = 1 };
    2
}

#[cfg_attr(kani, kani::footprint(returns(keep_mut(p) where p.bytes[1..hi()] as Reserved)))]
#[cfg_attr(kani, kani::ensures(|q: &*mut u8| *q == p as *mut u8))]
unsafe fn f(p: *mut [u8; 2]) -> *mut u8 {
    p as *mut u8
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
fn check_f() {
    let mut x: [u8; 2] = kani::any();
    let _ = unsafe { f(&raw mut x) };
}

fn main() {
    let mut x = [0u8; 2];
    let q = unsafe { f(&raw mut x) };
    unsafe { *q = 1 };
    assert_eq!(unsafe { C }, 0);
}
