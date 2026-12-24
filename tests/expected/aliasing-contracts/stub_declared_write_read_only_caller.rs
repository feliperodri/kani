// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint may declare more than its function does: `f`'s declares a write through `p`, and
//! `f` only reads. A caller passes a pointer to a promoted value's memory, which is read-only (a
//! raw-pointer constant, with the root tag of the allocation, so the borrow rules let the declared
//! write), and the program has no undefined behavior (Miri: none in `main`). The stub's replay of
//! the declared write is no write of the program's, so it applies no rule of read-only memory and
//! reports nothing: the caller's only failing checks are the footprint gate's.

#![allow(clippy::all)]

#[cfg_attr(kani, kani::footprint(wr(p)))]
unsafe fn f(p: *mut i32) -> i32 {
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: i32 = kani::any();
    let _ = unsafe { f(&raw mut a) };
}

const P: *const i32 = &4;

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let _ = unsafe { f(P as *mut i32) };
}

fn main() {
    let _ = unsafe { f(P as *mut i32) };
}
