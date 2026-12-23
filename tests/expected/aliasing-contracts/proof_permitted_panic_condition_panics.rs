// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! In the check of a contract that permits a panic (`panics_if(v > 3)`), a footprint condition
//! that panics where the contract permits a panic (`assert!(v <= 3)`) does not end the execution
//! as a permitted panic: a panic while a clause is evaluated is never permitted, so the condition's
//! panic fails the proof, rather than ending the execution before the body's undefined behavior
//! where `v > 3`. This holds whichever of the two attributes comes first (`f`, `g`), that is
//! whether the flag of the permitted panic is set before or after the footprint's clauses run
//! (Miri: UB in `main`).

#[cfg_attr(kani, kani::footprint(if { assert!(v <= 3); true } { wr(p), wr(q) } else { wr(p), wr(q) }))]
#[cfg_attr(kani, kani::modifies(q))]
#[cfg_attr(kani, kani::panics_if(v > 3))]
unsafe fn f(p: *mut u8, q: *mut u8, v: u8) {
    let _ = p;
    if v > 3 {
        let x = unsafe { &mut *q };
        unsafe { *q = 1 };
        *x = 2;
        panic!("big");
    }
}

#[cfg_attr(kani, kani::panics_if(v > 3))]
#[cfg_attr(kani, kani::footprint(if { assert!(v <= 3); true } { wr(p), wr(q) } else { wr(p), wr(q) }))]
#[cfg_attr(kani, kani::modifies(q))]
unsafe fn g(p: *mut u8, q: *mut u8, v: u8) {
    let _ = p;
    if v > 3 {
        let x = unsafe { &mut *q };
        unsafe { *q = 1 };
        *x = 2;
        panic!("big");
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { f(&raw mut a, &raw mut b, kani::any()) };
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
fn check_g() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { g(&raw mut a, &raw mut b, kani::any()) };
}

fn main() {
    let mut a = 0u8;
    let mut b = 0u8;
    unsafe { f(&raw mut a, &raw mut b, 7) };
}
