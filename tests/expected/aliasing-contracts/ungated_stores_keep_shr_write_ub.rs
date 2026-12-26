// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `stores` keep of a shared borrow, with undefined behavior at the caller: the body stores a
//! shared reborrow of `p`, and the caller writes through it. Kani reports the write through a
//! pointer with read permission only. Miri: the write is undefined behavior.

#[cfg_attr(kani, kani::footprint(rd(p), wr(out), stores((*out) = keep_shr(p))))]
#[cfg_attr(kani, kani::modifies(out))]
#[cfg_attr(kani, kani::ensures(|_r: &()| *out == p))]
unsafe fn f(p: *mut u8, out: &mut *mut u8) {
    let k: &u8 = unsafe { &*p };
    *out = k as *const u8 as *mut u8;
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut x: u8 = kani::any();
    let mut o: *mut u8 = std::ptr::null_mut();
    unsafe { f(&raw mut x, &mut o) };
}

fn caller_body() {
    let mut x = 0u8;
    let p = &raw mut x;
    let mut o: *mut u8 = std::ptr::null_mut();
    unsafe { f(p, &mut o) };
    unsafe { *o = 2 };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
