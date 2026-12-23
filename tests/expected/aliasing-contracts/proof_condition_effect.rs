// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint condition that writes memory fails the footprint's proofs as unsupported. The proof
//! evaluates the condition before the body, in specification mode: `zero(p)` sets `*p` to 0, so
//! the body would run only where `*p` is 0 and never reach its undefined behavior (a write
//! through `x` after a write through `q` disabled it), which the program, which never evaluates
//! the condition, reaches where `*p` is not 0 (Miri: UB in `main`). The plain proof and the
//! generated pointer harness both fail.

unsafe fn zero(p: *mut u8) -> bool {
    unsafe { *p = 0 };
    true
}

#[cfg_attr(kani, kani::footprint(if zero(p) { wr(p), wr(q) } else { wr(p), wr(q) }))]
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

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(2)]
fn check_f_generated() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { f(&raw mut a, &raw mut b) };
}

fn main() {
    let mut a = 5u8;
    let mut b = 0u8;
    unsafe { f(&raw mut a, &raw mut b) };
}
