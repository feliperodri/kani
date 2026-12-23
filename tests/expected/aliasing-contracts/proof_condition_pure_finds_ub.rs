// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The control of `proof_condition_effect`: the same body, with a condition that only reads
//! `*p`. The proof then runs the body where `*p` is not 0 too, and reports its undefined
//! behavior (Miri: UB in `main`).

unsafe fn is_set(p: *const u8) -> bool {
    unsafe { *p != 0 }
}

#[cfg_attr(kani, kani::footprint(if is_set(p) { wr(p), wr(q) } else { wr(p), wr(q) }))]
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
